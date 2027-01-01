# One turn more since the call
# ===========================
#
# Goes.law of ./lanes_inside_ahead.bend from the place of the walk: Next.law of ./lanes_next_turn.bend says where the walk of a lane is behind its last call, and what comes next there. LEMMA goes, with one premise for each case (Case.law):
#
#   Enter.law   the lane is at the enter of its own offer: there a hole may be evaluated, and Next.law says nothing (J12 c of handover/law-changes.txt)
#   Step.law    the machine makes a turn
#   Bulk.law    a turn with a mark
#   Past.law    the run of the program has its end
#   Gave.law    a helper gives up

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_sees.bend as Se
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Re
import ./lanes_went.bend as We
import ./lanes_steps.bend as Ts
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_quits_saves.bend as Qs
import ./lanes_lane_vars.bend as Lv
import ./lanes_turn_last.bend as Lg
import ./lanes_inside_law.bend as I
import ./lanes_inside_count.bend as Co
import ./lanes_inside_on.bend as On
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_busy.bend as Bu
import ./lanes_bulk.bend as Bk
import ./lanes_stay_kind.bend as Sk
import ./lanes_inside_step.bend as St
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_moves.bend as Mv
import ./lanes_inside_after.bend as Af
import ./lanes_inside_run.bend as Ru
import ./lanes_inside_plain.bend as Pl
import ./lanes_inside_still.bend as Sl
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_meets.bend as Mt
import ./lanes_block.bend as Bl
import ./lanes_live.bend as Lw
import ./lanes_next_turn.bend as Nx
import ./lanes_next_means.bend as Me2
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./lanes_kept_rule.bend as Kr
import ./lanes_host_starts.bend as Hs
import ./lanes_hosted.bend as Ho
import ./lanes_since_flag.bend as Sf
import ./lanes_track.bend as Tr
import ./lanes_behind_here.bend as Be
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_start.bend as Bs
import ./lanes_behind_open.bend as Bo
import ./lanes_jump_tasks.bend as J
import ./lanes_turns.bend as Tu
import ./lanes_stands_watch.bend as Wtr
import ./lanes_stands_now.bend as No
import ./lanes_here_slice.bend as Hsl
import ./lanes_inside_save.bend as Isv
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Lg0
import ../../tuning.bend as Tnn
import ./lane_named.bend as Nn
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Two(+h: L.Here) -> Nat:
  N.Prog.two(St.Prog(I.Tn(h)))

# What is known
# -------------

# the lane and the state before the turn
def Known(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space) -> Data:
  Gc.And(Gc.And(Ah.Before(q, h, x, u, a, i, cs, xs, ys, own, c, es), Gc.And(Ah.Cut(C.St.vs(x), vm, more), Ah.Space.is(L.Here.l(h), cs, s))), Gc.And(Bg.Sized(h, x, u), Gc.And(Bg.Lane(h, x, u), Bg.State(h, u, a, i, cs, xs, ys, own, c, es))))

# the way of the lane from its call c on
def Way(+h: L.Here, +x: Me.St, +i: N.Far, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now) -> Data:
  +g = St.Prog(I.Tn(h))
  +l = L.Here.l(h)
  Gc.And(Gc.And(Ah.Start.is(g, l, own, c, es, k, cs, s, at), Ah.Count.is(g, l, c, s, i, Ah.Number(now))), Gc.And(Ah.Goes.on(g, l, own, es, cs, s, at, now, vm, Ah.V(h, x)), Ah.Words(g, own, c, es, k, cs, s, at, So.Out(Two(h), C.St.vs(x), Ah.V(h, x)))))

def Told(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now) -> Data:
  Gc.And(Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s), Way(h, x, i, cs, own, c, es, vm, s, k, at, now))

# what comes out
def Ends(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +own: Maybe<&2, S.Own>, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +at: Ah.At, +now: Ah.Now) -> Type:
  L.OneOf(N.Means(I.Tn(h), a) & Ah.Went(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, Ah.Turns(now), vm, more, Ah.V(h, x)), Sk.Goes(h, x, u, a, Some{cs}))

# The place
# ---------

# the program with the number pg of pages, the call c with the memory m, and the cells that the lane knows there
def Fx(+h: L.Here, +pg: Nat) -> Ss.Fix:
  He.With(St.Fix(I.Tn(h)), pg)

def Cells.of(+l: Nat, +s: S.Space, at: Ah.At) -> S.Cells:
  match at:
    case Ah.At{_, _, +m, +ks, _, _, _}:
      Ht.Thin(l, Be.Mem(l, m), ks, s)

def Pose.of(+l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +s: S.Space, at: Ah.At) -> Mt.Pose:
  match at:
    case Ah.At{_, _, +m, _, _, +xs, _}:
      Bo.Pose(own, c, es, xs, k, Be.Mem(l, m), s)

# the walk came from the call c to its last call d, n blocks behind, and since then to the machine zh and the buffers w. The lane has the places p there
def Last(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +c: Mt.Pose, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +zh: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Gc.And(Gc.And(Mt.Blocks(n, N.Prog.blocks(g), c, d), Gc.Alt({n == 0n : Nat}, {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool})), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), Mt.Pose.mem(d), S.Cells.mem(cs))),
    Hp.Ex(S.Cpu, zd => Hp.Ex(Mm.Buffers, vd => Hp.Ex(Tr.Acts(), q => Gc.And(Gc.And(Mt.Here(g, x, l, d, zd, vd, S.Cells.with(cs, Mt.Pose.mem(d))), Bl.Where.is(l, N.Prog.layout(g), S.Cells.with(cs, Mt.Pose.mem(d)), Nx.Pose.space(d), p)), Ho.On(q, False{}, l, g, zd, vd, zh, w, hs))))))

# the lane stands at the call c
def Begun(+h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, at: Ah.At, +pg: Nat) -> Data:
  match at:
    case Ah.At{+x0, +u0, +m, +ks, _, +ns, _}:
      +l = L.Here.l(h)
      Mt.Here(St.Prog(I.Tn(h)), Fx(h, pg), l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m), s), x0, u0, Ht.Thin(l, Be.Mem(l, m), ks, s))

def Past.call(+h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat) -> Data:
  match now:
    case Ah.Now{_, +z, +w, _, _}:
      +l = L.Here.l(h)
      Gc.And(Begun(h, own, c, es, s, k, at, pg), Hp.Ex(N.Halfs(), hq => Last(St.Prog(I.Tn(h)), Fx(h, pg), l, Cells.of(l, s, at), Pose.of(l, own, c, es, k, s, at), d, p, n, z, w, hq)))

# A case
# ------

# what is next there
type Case is Data:
  Case.step{}
  Case.bulk{}
  Case.past{}
  Case.gave{}

def Case.is(r: Case, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers) -> Data:
  match r:
    case Case.step{}:
      Nx.Step(q, last, g, x, l, d, cs, z, w)
    case Case.bulk{}:
      Nx.Bulk(g, z, w)
    case Case.past{}:
      Nx.Past(g, x, l, d, z, w)
    case Case.gave{}:
      Nx.Gave(q, last, l, g, z, w)

def Next(+r: Case, +h: L.Here, +s: S.Space, +at: Ah.At, now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where) -> Data:
  match now:
    case Ah.Now{_, +z, +w, _, +last}:
      +l = L.Here.l(h)
      Case.is(r, Kr.Rule(Hs.Word.count(), Fx(h, pg), p), last, St.Prog(I.Tn(h)), Fx(h, pg), l, d, S.Cells.with(Cells.of(l, s, at), Mt.Pose.mem(d)), z, w)

# PREMISE, of each case
def Case.law(+r: Case, +q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Me2.Low(own, es, Bl.Call.below(c)) -> Past.call(h, own, c, es, s, k, at, now, pg, d, p, n) -> Next(r, h, s, at, now, pg, d, p) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, now)

def Step.law(+q: L.Deed) -> Type:
  Case.law(Case.step{}, q)

def Bulk.law(+q: L.Deed) -> Type:
  Case.law(Case.bulk{}, q)

def Past.law(+q: L.Deed) -> Type:
  Case.law(Case.past{}, q)

def Gave.law(+q: L.Deed) -> Type:
  Case.law(Case.gave{}, q)

# PREMISE: the last entry, or the own offer, is not below the call
def Enter.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Gc.Le(1n+List.length(&2, Fl.Frame, Bl.Call.below(c)), N.Entries.deep(es, S.Own.depth(own))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, now)

# What the state before the turn gives
# ------------------------------------

def zeroth(+w: Mm.Buffers, +v: Mm.Buffers, h: S.Words.both(5n, w, 0, 0n, v, 0, 0n)) -> {Me.Read(w, 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a

# the lane asks for nothing, so the walk asks for nothing
def status(l: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: N.Status.now(l, two, w, v)) -> S.Control.is(w, 0, 0):
  match l h:
    case 0n Inl{Tuple{a, _}}:
      a
    case 0n Inr{Tuple{+e, _}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, zeroth(w, v, e), z)
    case 1n+_ Inl{a}:
      a
    case 1n+_ Inr{+e}:
      Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, zeroth(w, v, e), z)

def counted(+g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, cs: S.Cells, +s: S.Space, at: Ah.At, +o: Mm.Buffers, h: Ah.Words(g, own, c, es, k, cs, s, at, o)) -> N.Entries.count(o, N.Prog.two(g), S.Own.count(own), es):
  match cs at h:
    case S.Cells{_, _, _, _} Ah.At{_, _, _, _, _, _, _} Tuple{a, _}:
      a

def known.of(h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, +wi: I.Wide(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), +tl: Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)), +op: St.Open(h, a, i, cs, C.St.bs(u)),
  +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +wa: Way(h, x, i, cs, own, c, es, vm, s, k, at, now)) -> Gc.And(Bg.Sized(h, x, u), Gc.And(Bg.Lane(h, x, u), Bg.State(h, u, a, i, cs, xs, ys, own, c, es))):
  match h x wi wk sv old tl op eq wa:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} +wi +wk +sv +old +tl +op +eq Tuple{_, Tuple{_, +hw}}:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +two = N.Prog.two(g)
      +v = Qs.At(l, two, bs)
      +bo = {St.bounds(h, a, i, C.St.bs(u), old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
      +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
      +hl = {Rn.few(l, wd, wi, K.p2.snd({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo)) : Gc.Le(1n+l, 64n)}
      +ft = {St.fits(h, a, i, C.St.bs(u), old) : M.Fits(d, two, wd, C.St.bs(u))}
      +la = {Iv.lane(h, Me.St{vs, bs}, u, hl, hr, ft, sv, wk) : Iv.Lane(l, two, vs, bs, v, C.St.bs(u))}
      +sz = {K.p2.fst(Gc.And(Le.Room(vs), So.Sized(two, v)), S.View.of(C.St.bs(u), l, two, So.Out(two, vs, v)), Pl.size.of(l, two, vs, bs, C.St.bs(u), la)) : Gc.And(Le.Room(vs), So.Sized(two, v))}
      +ln = {Lv.Known.len(h, Me.St{vs, bs}, Pl.known(h, Me.St{vs, bs}, wk)) : {List.length(&2, U32, vs) == 88n : Nat}}
      ((((hl, Qs.room(d, two, wd, C.St.bs(u), ft)), bo), (ft, Bf.few.of(So.Over(two, vs, v), two, vs, v, {==}, Bf.few.count(two, vs, v, K.p2.snd(Le.Room(vs), So.Sized(two, v), sz), S.Own.count(own), es, counted(g, own, c, es, k, cs, s, at, So.Out(two, vs, v), hw))))), (((Bf.cut(vs, ln), ln), (la, (wk, sv))), ((old, tl), (op, eq))))

# The call is no wrong one
# ------------------------

# the tasks of the state, with the one of the lane
def means.of(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +xs: St.Ts(), +ys: St.Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ts: St.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(q) : S.Blocks()}, right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, S.All{ts, ss, ck})) -> Bo.Means(q, sp, xs, ys, ss, ck, own, l, c, es):
  (rt, _) = right
  ((%eb : Lw.Right(_, sp); rt), (%eb : J.Means(_, sp, Me2.All(xs, ys, ss, ck, own, l, c, es)); (%eq : N.Means(N.Turn{g, q, sp, r, e, wd}, S.All{_, ss, ck}); me)))

def near(-G: Type, +g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, a: S.All, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Bo.Words(), +s: S.Space, +pg: Nat, +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(q) : S.Blocks()}, +lo: Me2.Low(own, es, Bl.Call.below(c)),
  right: M.Right(N.Turn{g, q, sp, r, e, wd}), me: N.Means(N.Turn{g, q, sp, r, e, wd}, a), h: Mt.Near(He.With(q, pg), Bo.Pose(own, c, es, ns, k, m, s))) -> G:
  match a eq me:
    case S.All{+ts, +ss, +ck} +eq me:
      Bo.wrong(G, q, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, h, means.of(g, q, sp, r, e, wd, xs, ys, ss, ck, ts, own, l, c, es, eq, eb, right, me))

# the program in the buffers is the one of the turn
def blocks.of(x: Ss.Fix, g: N.Prog, +u: Mm.Buffers, h: Tu.Prog.has(g, x, u)) -> {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}:
  match x g h:
    case Ss.Fix{_, _, _, _, _} N.Prog{_, _, _, _, _, _} Tuple{Tuple{_, e}, _}:
      e

# The start
# ---------

def Spots() -> Data:
  List<&2, Gc.Spot>

def All.rest(+ts: St.Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: S.Blocks(), +sp: Fl.Step) -> Type:
  S.Said.fine(ss, bs) & S.All.once(S.All{ts, ss, ck}) & S.Named.agree(S.Tasks.named(ts, S.Saids.named(ss))) & S.Check.comes(bs, sp, ck)

def tasks.back(+rest: St.Ts(), +y: S.Task, +ys: St.Ts(), +bs: S.Blocks(), +sp: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), f: S.Task.fine(bs, sp, y), h: S.Tasks.fine(Tl.Tasks.at(rest, Nc.Runs(l, own, c, es), ys), bs, sp) & S.Call.suits(bs, c)) -> S.Tasks.fine(Tl.Tasks.at(Con{y, rest}, Nc.Runs(l, own, c, es), ys), bs, sp) & S.Call.suits(bs, c):
  (r, b) = h
  ((f, r), b)

def suits.back(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +ts: St.Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}, o: All.rest(ts, ss, ck, N.Prog.blocks(g), sp), rl: N.All.real(S.All{ts, ss, ck}, N.Prog.blocks(g), sp),
  h: S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), N.Prog.blocks(g), sp) & S.Call.suits(N.Prog.blocks(g), c)) -> N.Means(N.Turn{g, q, sp, r, e, wd}, S.All{ts, ss, ck}) & S.Call.suits(N.Prog.blocks(g), c):
  (f, b) = h
  ((((%Equal.sym(St.Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), eq) : S.Tasks.fine(_, N.Prog.blocks(g), sp); f), o), rl), b)

# the call of the task is a good one. Means is given back
def tasks.suits(xs: St.Ts(), +ys: St.Ts(), +bs: S.Blocks(), +sp: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), h: S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), bs, sp)) -> S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), bs, sp) & S.Call.suits(bs, c):
  match xs h:
    case Nil{} Tuple{Tuple{a, Tuple{+b, d}}, r}:
      (((a, (b, d)), r), b)
    case Con{+y, +rest} Tuple{f, r}:
      tasks.back(rest, y, ys, bs, sp, own, l, c, es, f, tasks.suits(rest, ys, bs, sp, own, l, c, es, r))

def suits(h: L.Here, a: S.All, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}, me: N.Means(I.Tn(h), a)) -> N.Means(I.Tn(h), a) & S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c):
  match h a eq me:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, _, _, _, _, _, _, _} S.All{+ts, +ss, +ck} +eq Tuple{Tuple{f, o}, rl}:
      suits.back(g, q, sp, r, e, wd, ts, ss, ck, xs, ys, own, l, c, es, eq, o, rl, tasks.suits(xs, ys, N.Prog.blocks(g), sp, own, l, c, es, (%eq : S.Tasks.fine(_, N.Prog.blocks(g), sp); f)))

# as `start` of ./lanes_behind_start.bend, which takes Means
def stands(h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +now: Ah.Now, +vm: Vs(),
  +su: S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c), sz: Bg.Sized(h, x, u), ln: Bg.Lane(h, x, u), st: Bg.State(h, u, a, i, cs, xs, ys, own, c, es), +sa: Ah.Space.is(L.Here.l(h), cs, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, now, vm, Bg.V0(h, x)),
  +wa: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, Ah.At{z, b, m, ks, hs, ns, ms}, Bg.Out(h, x))) -> Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, z, b, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}):
  match h su sz ln st sa sr go wa:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +a0, +j0, +b0} +su Tuple{Tuple{Tuple{+hl, +ro}, Tuple{+hr, _}}, Tuple{+ft, _}} Tuple{_, Tuple{+la, Tuple{+wk, +sv}}} Tuple{Tuple{+ol, _}, Tuple{+op, +eq}} +sa +sr +go +wa:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, a0, j0, b0) : L.Here}
      +v = {Bg.V0(h, x) : Mm.Buffers}
      +se = {Bs.seen(g, l, own, es, cs, s, z, b, m, ks, hs, ns, ms, now, vm, v, go) : Gc.And(Se.Lane.memory(ks, cs, m), Hsl.Same(v, b))}
      +ld = {Bs.old(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, C.St.bs(u), ol) : Bs.Loaded(g, q, C.St.bs(u))}
      (Bs.both(l, g, q, sp, r, e, wd, d, w0, most, a0, j0, b0, x, u, a, i, cs, s, c, k, z, b, m, ks, own, es, ns, ms, Bg.Out(h, x), hl, hr, ft, sa, su, ld, Hsl.then(C.St.bs(u), v, b, Bs.parts(l, N.Prog.two(g), C.St.vs(x), C.St.bs(x), v, C.St.bs(u), la), Lg0.snd(Se.Lane.memory(ks, cs, m), Hsl.Same(v, b), se)),
        Isv.small(N.Prog.two(g), ro), Lg0.fst(Se.Lane.memory(ks, cs, m), Hsl.Same(v, b), se), wa, Bs.called(g, l, own, c, es, k, cs, s, z, b, m, ks, hs, ns, ms, sr), wk, sv, op), blocks.of(q, g, C.St.bs(u), K.p2.fst(Tu.Prog.has(g, q, C.St.bs(u)), Gc.And({N.Prog.layout(g) == Tnn.layout() : Rt.Layout}, Nn.Fix.fine(q)), ld)))

# The place, and what is next
# ---------------------------

def near.at(-G: Type, h: L.Here, +a: S.All, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Bo.Words(), +s: S.Space, +pg: Nat, +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}, +lo: Me2.Low(own, es, Bl.Call.below(c)),
  right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), n: Mt.Near(Fx(h, pg), Bo.Pose(own, c, es, ns, k, m, s))) -> G:
  match h eq eb right me n:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, _, +l, _, _, _, _, _} +eq +eb right me n:
      near(G, g, q, sp, r, e, wd, a, xs, ys, own, l, c, es, ns, k, m, s, pg, eq, eb, lo, right, me, n)

# the four cases
def Four(+q0: L.Deed) -> Type:
  Step.law(q0) & Bulk.law(q0) & Past.law(q0) & Gave.law(q0)

def last.of(+q0: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)), +he: Begun(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, pg),
  la: Nx.Last(Hs.Word.count(), last, St.Prog(I.Tn(h)), Fx(h, pg), L.Here.l(h), Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s), Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s), z, w, hs)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match rules la:
    case Tuple{st, _} Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, Inl{Inl{+y}}}}}}}}}}}}:
      st(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(pg)(d)(p)(n)(right)(me)(to)(lo)((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))))(y)
    case Tuple{_, Tuple{bk, _}} Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, Inl{Inr{+y}}}}}}}}}}}}:
      bk(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(pg)(d)(p)(n)(right)(me)(to)(lo)((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))))(y)
    case Tuple{_, Tuple{_, Tuple{ps, _}}} Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, Inr{Inl{+y}}}}}}}}}}}}:
      ps(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(pg)(d)(p)(n)(right)(me)(to)(lo)((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))))(y)
    case Tuple{_, Tuple{_, Tuple{_, gv}}} Tuple{+n, Tuple{+d, Tuple{+bt, Tuple{+sy, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{+p, Tuple{+hw, Tuple{+on, Inr{Inr{+y}}}}}}}}}}}}:
      gv(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(pg)(d)(p)(n)(right)(me)(to)(lo)((he, (hs, ((bt, sy), (zd, (vd, (q, (hw, on))))))))(y)

def found(+q0: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)),
  +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}, +he: Begun(h, own, c, es, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, pg),
  f: Nx.Found(Hs.Word.count(), last, St.Prog(I.Tn(h)), Fx(h, pg), L.Here.l(h), Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s), Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s), z, w, hs)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match f:
    case Inl{n}:
      near.at(Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), h, a, xs, ys, own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s, pg, eq, eb, lo, right, me, n)
    case Inr{la}:
      last.of(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, rules, right, me, to, lo, he, la)

def walked(+q0: L.Deed, nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)),
  +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +eb: {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}, +ct: S.Control.is(w, 0, 0),
  sn: Hp.Ex(Tr.Acts(), as => Sf.On(as, False{}, last, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, hs)), f: He.At(St.Prog(I.Tn(h)), Fx(h, pg), L.Here.l(h), c, k, Be.Mem(L.Here.l(h), m), s, Wtr.Trees(No.Kinds(own, c, es, ns)), x0, u0, Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match sn f:
    case _ Inl{n}:
      near.at(Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), h, a, xs, ys, own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s, pg, eq, eb, lo, right, me, n)
    case Tuple{+as, Tuple{+a1, Tuple{+b1, fl}}} Inr{+he}:
      found(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, rules, right, me, to, lo, eq, eb, he,
        nx(Hs.Word.count())(last)(St.Prog(I.Tn(h)))(Fx(h, pg))(L.Here.l(h))(Bo.Pose(own, c, es, ns, k, Be.Mem(L.Here.l(h), m), s))(x0)(u0)(Ht.Thin(L.Here.l(h), Be.Mem(L.Here.l(h), m), ks, s))(as)(z)(w)(hs)(he)((a1, b1))(fl)(ct))

# Together
# --------

# what the clause of the way says of the walk
def way.now(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: Vs(), +v: Mm.Buffers, +z0: S.Control.is(v, 0, 0), h: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v)) -> Gc.And(N.Since(j, l, g, x0, u0, z, w, last, hs), S.Control.is(w, 0, 0)):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{si, Tuple{Tuple{_, Tuple{Tuple{+sn, _}, _}}, _}}:
      (si, status(l, two, w, v, z0, sn))


def control(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, h: Iv.Lane(l, two, vs, bs, v, us)) -> S.Control.is(v, 0, 0):
  match h:
    case Tuple{_, Tuple{_, Tuple{z, _}}}:
      z

def lane.of(+h: L.Here, +x: Me.St, +u: Me.St, b: Bg.Lane(h, x, u)) -> Iv.Lane(L.Here.l(h), Two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u)):
  match b:
    case Tuple{_, Tuple{a, _}}:
      a

def begun(+q0: L.Deed, h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  be: Gc.And(Ah.Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), Gc.And(Ah.Cut(C.St.vs(x), vm, more), Ah.Space.is(L.Here.l(h), cs, s))), wy: Way(h, x, i, cs, own, c, es, vm, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), +su: S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c), b: Gc.And(Bg.Sized(h, x, u), Gc.And(Bg.Lane(h, x, u), Bg.State(h, u, a, i, cs, xs, ys, own, c, es)))) -> Gc.And(Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), Gc.And(Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0)))):
  match h be wy su b:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b9, +j0, +b0} Tuple{+bf, Tuple{+cu, +sa}} Tuple{Tuple{+sr, +ci}, Tuple{+go, +wa}} +su Tuple{+sz, Tuple{+ln, +st}}:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b9, j0, b0) : L.Here}
      ((((bf, (cu, sa)), (sz, (ln, st))), ((sr, ci), (go, wa))), (stands(h, x, u, a, i, cs, xs, ys, own, c, es, s, k, x0, u0, m, ks, hs, ns, ms, Ah.Now{j, z, w, t, last}, vm, su, sz, ln, st, sa, sr, go, wa),
        way.now(g, l, own, es, cs, s, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, vm, Bg.V0(h, x), control(l, N.Prog.two(g), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u), lane.of(h, x, u, ln)), go)))

def begin(+q0: L.Deed, h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  be: Ah.Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), +cu: Ah.Cut(C.St.vs(x), vm, more), +sa: Ah.Space.is(L.Here.l(h), cs, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}), +ci: Ah.Count.is(St.Prog(I.Tn(h)), L.Here.l(h), c, s, i, Ah.Number(Ah.Now{j, z, w, t, last})), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, Ah.V(h, x)), +wa: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Ah.V(h, x))), +su: S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c)) -> Gc.And(Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), Gc.And(Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0)))):
  match h x be cu sa sr ci go wa su:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} Tuple{Tuple{Tuple{+am, +wi}, Tuple{+bd, +dq}}, Tuple{Tuple{+wk, +sv}, Tuple{Tuple{+old, +tl}, Tuple{Tuple{+op, +eq}, +tk}}}} +cu +sa +sr +ci +go +wa +su:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +way = {((sr, ci), (go, wa)) : Way(h, Me.St{vs, bs}, i, cs, own, c, es, vm, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last})}
      begun(q0, h, Me.St{vs, bs}, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, ((((am, wi), (bd, dq)), ((wk, sv), ((old, tl), ((op, eq), tk)))), (cu, sa)), way, su,
        known.of(h, Me.St{vs, bs}, u, a, i, cs, xs, ys, own, c, es, vm, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, wi, wk, sv, old, tl, op, eq, way))

def split(+q0: L.Deed, nx: Nx.Next.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +lo: Me2.Low(own, es, Bl.Call.below(c)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, b: Gc.And(Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), Gc.And(Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0))))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match b:
    case Tuple{+to, Tuple{Tuple{Tuple{_, Tuple{+pg, he}}, +eb}, Tuple{+si, +ct}}}:
      walked(q0, nx, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, pg, rules, right, me, to, lo, eq, eb, ct, Sf.of.since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs, si), he)

def decided(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, rules: Four(q0), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, b: Gc.And(Told(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}), Gc.And(Gc.And(Be.Stands(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), cs, L.Here.l(h), s, c, k, x0, u0, ks, own, es, ns, ms, Bg.Out(h, x), Be.Mem(L.Here.l(h), m)), {N.Prog.blocks(St.Prog(I.Tn(h))) == Ss.Fix.bs(St.Fix(I.Tn(h))) : S.Blocks()}), Gc.And(N.Since(j, L.Here.l(h), St.Prog(I.Tn(h)), x0, u0, z, w, last, hs), S.Control.is(w, 0, 0)))), d: Gc.Alt(Me2.Low(own, es, Bl.Call.below(c)), Gc.Le(1n+List.length(&2, Fl.Frame, Bl.Call.below(c)), N.Entries.deep(es, S.Own.depth(own))))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  match b d:
    case b0 Inl{+lo}:
      split(q0, nx, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, rules, right, me, lo, eq, b0)
    case Tuple{+to, _} Inr{+no}:
      en(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(Ah.At{x0, u0, m, ks, hs, ns, ms})(Ah.Now{j, z, w, t, last})(right)(me)(to)(no)

def opened(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +u0: Mm.Buffers, +m: Bo.Words(), +ks: Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, rules: Four(q0), right: M.Right(I.Tn(h)), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +be: Ah.Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), +cu: Ah.Cut(C.St.vs(x), vm, more), +sa: Ah.Space.is(L.Here.l(h), cs, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}), +ci: Ah.Count.is(St.Prog(I.Tn(h)), L.Here.l(h), c, s, i, Ah.Number(Ah.Now{j, z, w, t, last})), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, Ah.V(h, x)),
  +wa: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Ah.V(h, x))), ms0: N.Means(I.Tn(h), a) & S.Call.suits(N.Prog.blocks(St.Prog(I.Tn(h))), c)) -> Ends(h, x, u, a, cs, own, es, vm, more, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}):
  (me, +su) = ms0
  decided(q0, nx, en, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, rules, right, me, eq, begin(q0, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, be, cu, sa, sr, ci, go, wa, su),
    Gm.le.or(N.Entries.deep(es, S.Own.depth(own)), List.length(&2, Fl.Frame, Bl.Call.below(c))))

def eq.of(+q0: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), be: Ah.Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es)) -> {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}:
  match be:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, eq}, _}}}}:
      eq

def at.of(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), rules: Four(q0), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, at: Ah.At, now: Ah.Now, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +be: Ah.Before(q0, h, x, u, a, i, cs, xs, ys, own, c, es), +cu: Ah.Cut(C.St.vs(x), vm, more), +sa: Ah.Space.is(L.Here.l(h), cs, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), +ci: Ah.Count.is(St.Prog(I.Tn(h)), L.Here.l(h), c, s, i, Ah.Number(now)), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vm, Ah.V(h, x)),
  +wa: Ah.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, at, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Ah.V(h, x)))) -> Ends(h, x, u, a, cs, own, es, vm, more, s, at, now):
  match at now right me be cu sa sr ci go wa:
    case Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Ah.Now{+j, +z, +w, +t, +last} right me +be +cu +sa +sr +ci +go +wa:
      +eq = {eq.of(q0, h, x, u, a, i, cs, xs, ys, own, c, es, be) : {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}}
      opened(q0, nx, en, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, x0, u0, m, ks, hs, ns, ms, j, z, w, t, last, rules, right, eq, be, cu, sa, sr, ci, go, wa, suits(h, a, xs, ys, own, L.Here.l(h), c, es, eq, me))

# LEMMA
def goes(+q0: L.Deed, nx: Nx.Next.law(), en: Enter.law(q0), rules: Four(q0)) -> Ah.Goes.law(q0):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +now => right => me => +be => +cu => +sa => +sr => +ci => +go => +wa =>
    at.of(q0, nx, en, rules, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, right, me, be, cu, sa, sr, ci, go, wa)
