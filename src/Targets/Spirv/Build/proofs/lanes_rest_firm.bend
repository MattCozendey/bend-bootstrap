# A turn of a marked jump that is not Firm, for each kind
# ======================================================
#
# LEMMA rest: Rest.law of ./lanes_behind_law.bend. The walk of the lane makes one turn more (Next.law of ./lanes_next_turn.bend), and the kind has one premise for each place behind it, as in ./lanes_inside_goes.bend and ./lanes_inside_case.bend. Those two ask for a kind of Among; here the jump is not Firm instead.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_all.bend as Tl
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_here.bend as Be
import ./lanes_behind_law.bend as Lw3
import ./lanes_behind_open.bend as Bo
import ./lanes_block.bend as Bl
import ./lanes_bulk.bend as Bk
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_busy.bend as Bu
import ./lanes_inside_case.bend as Cs
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_goes.bend as Go
import ./lanes_inside_goes.bend as Gs
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_kept_rule.bend as Kr
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_meets.bend as Mt
import ./lanes_next_call.bend as Nc
import ./lanes_next_means.bend as Me2
import ./lanes_next_turn.bend as Nx
import ./lanes_now.bend as N
import ./lanes_saves_on.bend as So
import ./lanes_since_flag.bend as Sf
import ./lanes_stands_now.bend as No
import ./lanes_stands_watch.bend as Wtr
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_track.bend as Tr

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# what Goes.law of ./lanes_inside_ahead.bend is told, for a jump that is not Firm
def Before(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es()) -> Data:
  Gc.And(Gc.And(Gc.And({Fm.Firm(L.Here.n(h), x) == False{} : Bool}, I.Wide(h)), Gc.And(L.Bounds(h), {L.Deed.of(L.Here.n(h), x) == q : L.Deed})), Gc.And(Gc.And(I.Works(h, x), I.Saves(h, x, u)), Gc.And(Gc.And(I.Old(h, a, i, C.St.bs(u)), Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u))),
    Gc.And(Gc.And(St.Open(h, a, i, cs, C.St.bs(u)), {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}),
      Gc.And(S.Records.at(es, cs), Cl.Told(St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), L.Here.l(h), own, es, Bg.Out(h, x)))))))

# the lane and the state before the turn
def Known(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space) -> Data:
  Gc.And(Gc.And(Before(q, h, x, u, a, i, cs, xs, ys, own, c, es), Gc.And(Ah.Cut(C.St.vs(x), vm, more), Ah.Space.is(L.Here.l(h), cs, s))), Gc.And(Bg.Sized(h, x, u), Gc.And(Bg.Lane(h, x, u), Bg.State(h, u, a, i, cs, xs, ys, own, c, es))))

def Told(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now) -> Data:
  Gc.And(Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s), Gs.Way(h, x, i, cs, own, c, es, vm, s, k, at, now))

# what comes out
def Ends(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +own: Maybe<&2, S.Own>, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +at: Ah.At, +now: Ah.Now) -> Type:
  Sk.Goes(h, x, u, a, Some{cs})

# PREMISE, of each case
def Case.law(+r: Gs.Case, +q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Me2.Low(own, es, Bl.Call.below(c)) -> Gs.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n) -> Gs.Next(r, h, s, at, now, pg, d, p) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, now)

def Step.law(+q: L.Deed) -> Type:
  Case.law(Gs.Case.step{}, q)

def Bulk.law(+q: L.Deed) -> Type:
  Case.law(Gs.Case.bulk{}, q)

def Past.law(+q: L.Deed) -> Type:
  Case.law(Gs.Case.past{}, q)

def Gave.law(+q: L.Deed) -> Type:
  Case.law(Gs.Case.gave{}, q)

# PREMISE: the last entry, or the own offer, is not below the call
def Enter.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Gc.Le(1n+List.length(&2, Fl.Frame, Bl.Call.below(c)), N.Entries.deep(es, S.Own.depth(own))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, now)

# the four cases
def Four(+q0: L.Deed) -> Type:
  Step.law(q0) & Bulk.law(q0) & Past.law(q0) & Gave.law(q0)

def last.of(+q0: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Gs.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)), +he: Gs.Begun(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, pg),
  la: Nx.Last(Hs.Word.count(), last, St.Prog(I.Tn(h)), Gs.Fx(h, pg), L.Here.l(h), Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s), Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s), z, w, hs)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match rules la:
    case Tuple{st, _} Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, Inl{Inl{+y}}}}}}}}}}}}:
      st(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(pg)(d)(p)(n)(right)(me)(to)(lo)((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))))(y)
    case Tuple{_, Tuple{bk, _}} Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, Inl{Inr{+y}}}}}}}}}}}}:
      bk(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(pg)(d)(p)(n)(right)(me)(to)(lo)((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))))(y)
    case Tuple{_, Tuple{_, Tuple{ps, _}}} Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, Inr{Inl{+y}}}}}}}}}}}}:
      ps(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(pg)(d)(p)(n)(right)(me)(to)(lo)((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))))(y)
    case Tuple{_, Tuple{_, Tuple{_, gv}}} Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, Inr{Inr{+y}}}}}}}}}}}}:
      gv(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(pg)(d)(p)(n)(right)(me)(to)(lo)((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))))(y)

def found(+q0: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Gs.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)),
  +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}, +he: Gs.Begun(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, pg),
  f: Nx.Found(Hs.Word.count(), last, St.Prog(I.Tn(h)), Gs.Fx(h, pg), L.Here.l(h), Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s), Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s), z, w, hs)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match f:
    case Inl{n}:
      Gs.near.at(Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), h, a, xs, ys, own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s, pg, eq, eb, lo, right, me, n)
    case Inr{la}:
      last.of(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, rules, right, me, to, lo, he, la)

def walked(+q0: L.Deed, nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Gs.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)),
  +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}, +ct: S.Control.is(w, 0, 0),
  sn: Hp.Ex(Tr.Acts(), as => Sf.On(as, False{}, last, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, hs)), f: He.At(St.Prog(I.Tn(h)), Gs.Fx(h, pg), L.Here.l(h), c, k, Be.Mem(L.Here.l(h), m), s, Wtr.Trees(No.Kinds(own, c, es, ns)), x0, u0, Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match sn f:
    case _ Inl{n}:
      Gs.near.at(Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), h, a, xs, ys, own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s, pg, eq, eb, lo, right, me, n)
    case Tuple{+as, Tuple{+a1, Tuple{+b1, fl}}} Inr{+he}:
      found(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, rules, right, me, to, lo, eq, eb, he,
        nx(Hs.Word.count())(last)(St.Prog(I.Tn(h)))(Gs.Fx(h, pg))(L.Here.l(h))(Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s))(x0)(u0)(Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s))(as)(z)(w)(hs)(he)((a1, b1))(fl)(ct))

def begun(+q0: L.Deed, h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Gs.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  be: Gc.And(Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), Gc.And(Ah.Cut(C.St.vs(x), vm, more), Ah.Space.is(L.Here.l(h), cs, s))), wy: Gs.Way(h, x, i, cs, own, c, es, vm, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), +su: S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c), b: Gc.And(Bg.Sized(h, x, u), Gc.And(Bg.Lane(h, x, u), Bg.State(h, u, a, i, cs, xs, ys, own, c, es)))) -> Gc.And(Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), Gc.And(Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0)))):
  match h be wy su b:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b9, +j0, +b0} Tuple{+bf, Tuple{+cu, +sa}} Tuple{Tuple{+sr, +ci}, Tuple{+go, +wa}} +su Tuple{+sz, Tuple{+ln, +st}}:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b9, j0, b0) : L.Here}
      ((((bf, (cu, sa)), (sz, (ln, st))), ((sr, ci), (go, wa))), (Gs.stands(h, x, u, a, i, cs, xs, ys, own, c, es, s, k, x0, u0, m, ks, hs, ns, ms, Ah.Now{j, z, w, t, last}, vm, su, sz, ln, st, sa, sr, go, wa),
        Gs.way.now(g, l, own, es, cs, s, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, vm, Bg.V0(h, x), Gs.control(l, N.Prog.two(g), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u), Gs.lane.of(h, x, u, ln)), go)))

def begin(+q0: L.Deed, h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Gs.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  be: Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), +cu: Ah.Cut(C.St.vs(x), vm, more), +sa: Ah.Space.is(L.Here.l(h), cs, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}), +ci: Ah.Count.is(L.Here.l(h), i, Ah.Number(Ah.Now{j, z, w, t, last})), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, Ah.V(h, x)), +wa: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Ah.V(h, x))), +su: S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c)) -> Gc.And(Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), Gc.And(Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0)))):
  match h x be cu sa sr ci go wa su:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} Tuple{Tuple{Tuple{+am, +wi}, Tuple{+bd, +dq}}, Tuple{Tuple{+wk, +sv}, Tuple{Tuple{+old, +tl}, Tuple{Tuple{+op, +eq}, +tk}}}} +cu +sa +sr +ci +go +wa +su:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +way = {((sr, ci), (go, wa)) : Gs.Way(h, Me.St{vs, bs}, i, cs, own, c, es, vm, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last})}
      begun(q0, h, Me.St{vs, bs}, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, ((((am, wi), (bd, dq)), ((wk, sv), ((old, tl), ((op, eq), tk)))), (cu, sa)), way, su,
        Gs.known.of(h, Me.St{vs, bs}, u, a, i, cs, xs, ys, own, c, es, vm, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, wi, wk, sv, old, tl, op, eq, way))

def split(+q0: L.Deed, nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Gs.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +lo: Me2.Low(own, es, Bl.Call.below(c)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, b: Gc.And(Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), Gc.And(Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0))))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match b:
    case Tuple{+to, Tuple{Tuple{Tuple{_, Tuple{+pg, he}}, +eb}, Tuple{+si, +ct}}}:
      walked(q0, nx, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, rules, right, me, to, lo, eq, eb, ct, Sf.of.since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs, si), he)

def decided(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Gs.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, b: Gc.And(Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), Gc.And(Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0)))), d: Gc.Alt(Me2.Low(own, es, Bl.Call.below(c)), Gc.Le(1n+List.length(&2, Fl.Frame, Bl.Call.below(c)), N.Entries.deep(es, S.Own.depth(own))))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match b d:
    case b0 Inl{+lo}:
      split(q0, nx, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, rules, right, me, lo, eq, b0)
    case Tuple{+to, _} Inr{+no}:
      en(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(right)(me)(to)(no)

def opened(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Gs.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, rules: Four(q0), right: M.Right(I.Tn(h)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +be: Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), +cu: Ah.Cut(C.St.vs(x), vm, more), +sa: Ah.Space.is(L.Here.l(h), cs, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}), +ci: Ah.Count.is(L.Here.l(h), i, Ah.Number(Ah.Now{j, z, w, t, last})), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, Ah.V(h, x)),
  +wa: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Ah.V(h, x))), ms0: N.Means(I.Tn(h), a) & S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  (me, +su) = ms0
  decided(q0, nx, en, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, rules, right, me, eq, begin(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, be, cu, sa, sr, ci, go, wa, su),
    Gm.le.or(N.Entries.deep(es, S.Own.depth(own)), List.length(&2, Fl.Frame, Bl.Call.below(c))))

def eq.of(+q0: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), be: Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es)) -> {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}:
  match be:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, eq}, _}}}}:
      eq

def at.of(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), rules: Four(q0), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, at: Ah.At, now: Ah.Now, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +be: Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), +cu: Ah.Cut(C.St.vs(x), vm, more), +sa: Ah.Space.is(L.Here.l(h), cs, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), +ci: Ah.Count.is(L.Here.l(h), i, Ah.Number(now)), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vm, Ah.V(h, x)),
  +wa: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, at, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Ah.V(h, x)))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, now):
  match at now right me be cu sa sr ci go wa:
    case Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Ah.Now{+j, +z, +w, +t, +last} right me +be +cu +sa +sr +ci +go +wa:
      +eq = {eq.of(q0, h, x, u, a, i, cs, xs, ys, own, c, es, be) : {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}}
      opened(q0, nx, en, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, rules, right, eq, be, cu, sa, sr, ci, go, wa, Gs.suits(h, a, xs, ys, own, L.Here.l(h), c, es, eq, me))

# PREMISE, of each kind of place
def Site.law(+r: Cs.Site, +q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Me2.Low(own, es, Bl.Call.below(c)) -> Gs.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) ->
      Cs.Made(goes, last, Kr.Rule(Hs.Word.count(), Gs.Fx(h, pg), p), St.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cs.Site.is(r, goes, St.Prog(I.Tn(h)), Gs.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Gs.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, Ah.Now{j, z, w, t, last})

def Sites(+q: L.Deed) -> Type:
  Site.law(Cs.Site.stay{}, q) & Site.law(Cs.Site.trap{}, q) & Site.law(Cs.Site.call{}, q) & Site.law(Cs.Site.back{}, q)

def by(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), rules: Sites(q), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)), +pc: Gs.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n),
  +m: Cs.Made(goes, last, Kr.Rule(Hs.Word.count(), Gs.Fx(h, pg), p), St.Prog(I.Tn(h)), z, w, z1, u1, gs), f: Cs.Found(goes, St.Prog(I.Tn(h)), Gs.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Gs.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, Ah.Now{j, z, w, t, last}):
  match rules f:
    case Tuple{f, _} Tuple{Cs.Site.stay{}, +y}:
      f(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(right)(me)(to)(lo)(pc)(m)(y)
    case Tuple{_, Tuple{f, _}} Tuple{Cs.Site.trap{}, +y}:
      f(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(right)(me)(to)(lo)(pc)(m)(y)
    case Tuple{_, Tuple{_, Tuple{f, _}}} Tuple{Cs.Site.call{}, +y}:
      f(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(right)(me)(to)(lo)(pc)(m)(y)
    case Tuple{_, Tuple{_, Tuple{_, f}}} Tuple{Cs.Site.back{}, +y}:
      f(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(right)(me)(to)(lo)(pc)(m)(y)

def step.at(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, rules: Sites(q), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)), +pc: Gs.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n),
  y: Nx.Step(Kr.Rule(Hs.Word.count(), Gs.Fx(h, pg), p), last, St.Prog(I.Tn(h)), Gs.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Gs.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, Ah.Now{j, z, w, t, last}):
  match y:
    case Tuple{+goes, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+st, Tuple{+sy, +ah}}}}}}:
      by(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, rules, right, me, to, lo, pc, (st, sy), Cs.found.at(goes, last, Kr.Rule(Hs.Word.count(), Gs.Fx(h, pg), p), St.Prog(I.Tn(h)), Gs.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Gs.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1, ah, sy))

def step.now(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, rules: Sites(q), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now), +lo: Me2.Low(own, es, Bl.Call.below(c)), +pc: Gs.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n),
  y: Gs.Next(Go.Case.step{}, h, s, at, now, pg, d, p)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, now):
  match now right me to lo pc y:
    case Ah.Now{+j, +z, +w, +t, +last} right me +to +lo +pc y:
      step.at(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, rules, right, me, to, lo, pc, y)

# LEMMA
def step(+q: L.Deed, rules: Sites(q)) -> Step.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +now => +pg => +d => +p => +n => right => me => +to => +lo => +pc => y =>
    step.now(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, pg, d, p, n, rules, right, me, to, lo, pc, y)

# The whole law
# -------------

# PREMISE: the lane is on the way to a call, or in a collection
def Away.law(+q0: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed} -> {Fm.Firm(L.Here.n(h), x) == False{} : Bool} -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Gc.Alt(Bf.Comes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)), Bf.Gathers(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> Sk.Goes(h, x, u, a, Some{cs})

def before(+q0: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +wi: I.Wide(h), +bd: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed}, +fr: {Fm.Firm(L.Here.n(h), x) == False{} : Bool}, gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Gc.And(Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), Gc.And(Ah.Cut(C.St.vs(x), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x))), Ah.Space.is(L.Here.l(h), cs, s))):
  match gr:
    case Tuple{Tuple{_, Tuple{Tuple{cu, _}, Tuple{_, Tuple{wk, sv}}}}, Tuple{Tuple{ol, oe}, Tuple{Tuple{Tuple{rc, sa}, tl}, _}}}:
      ((((fr, wi), (bd, dq)), ((wk, sv), (ol, (oe, (rc, tl))))), (cu, sa))

def way(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), rules: Four(q0), away: Away.law(q0), h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed}, +fr: {Fm.Firm(L.Here.n(h), x) == False{} : Bool}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s), b: Gc.And(Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), Gc.And(Ah.Cut(C.St.vs(x), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x))), Ah.Space.is(L.Here.l(h), cs, s))), o: Bf.On(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> Sk.Goes(h, x, u, a, Some{cs}):
  match h right me wi bd dq fr gr b o:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b9, +j0, +b0} right me +wi +bd +dq +fr +gr Tuple{+be, Tuple{+cu, +sa}} Inl{Tuple{+at, Tuple{+now, Tuple{+k, Tuple{Tuple{+sr, +ci}, Tuple{+go, +wa}}}}}}:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b9, j0, b0) : L.Here}
      at.of(q0, nx, en, rules, h, x, u, a, i, cs, xs, ys, own, c, es, Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), s, k, at, now, right, me, be, cu, sa, sr, ci, go, wa)
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b9, +j0, +b0} right me +wi +bd +dq +fr +gr _ Inr{od}:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b9, j0, b0) : L.Here}
      away(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(s)(right)(me)(wi)(bd)(dq)(fr)(gr)(od)

# LEMMA
def rest(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), rules: Four(q0), away: Away.law(q0)) -> Lw3.Rest.law(q0):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +s => right => me => +wi => +bd => +dq => +fr => +gr =>
    way(q0, nx, en, rules, away, h, x, u, a, i, cs, xs, ys, own, c, es, s, right, me, wi, bd, dq, fr, gr, before(q0, h, x, u, a, i, cs, xs, ys, own, c, es, s, wi, bd, dq, fr, gr), Lw3.on.of(h, x, u, a, i, cs, xs, ys, own, c, es, s, gr))
