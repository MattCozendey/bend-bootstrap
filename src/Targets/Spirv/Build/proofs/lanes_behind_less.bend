# A jump to the next call, with other entries behind it
# ======================================================
#
# Less.law: what the owner of a kind shows whose turn comes to the next call e of the walk and leaves the task with the entries es2. Each of them was there, or is new. z9: the lane behind the operation, w9: what it would save there, ds: the cells.
# LEMMA ends: then Ends.law of ./lanes_behind_own.bend.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/passes.bend as Pa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_after.bend as Af
import ./lanes_behind_fewer.bend as Fe
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_goes.bend as Go
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_here.bend as Be
import ./lanes_behind_open.bend as Bo
import ./lanes_behind_own.bend as Ow
import ./lanes_behind_spaces.bend as Bsp
import ./lanes_behind_walk.bend as Wk
import ./lanes_bulk.bend as Blk
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_step.bend as St
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_main.bend as M
import ./lanes_meets.bend as Mt
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_words.bend as Lw

def Vs() -> Data:
  List<&2, U32>

# the lane came to e
def Out(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Vs(), +v2: Mm.Buffers, +pg: Nat, +z1: S.Cpu, +u1: Mm.Buffers, +k1: Nat, +e: Ss.Call, +w1: Nt.Wd, +m2: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +t2: Mm.Buffers) -> Type:
  Sigma<&2, &1, List<&2, S.Entry>, es2 => Sigma<&2, &1, Me.St, z9 => Sigma<&2, &1, Me.St, w9 => Sigma<&2, &1, S.Cells, ds => Sk.Old(S.Entries.ids(es2), S.Entries.ids(es), S.Cells{m1, shown, notes, ss}) & {L.Run(Pa.Pass(), L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Does(Lc.After.code(), L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), z9) : Maybe<&2, Me.St>} & {Lc.Known.fn(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), z9) == True{} : Bool} &
        Gc.And(Ln.Called.vars(Lc.After.code(), St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), z9), Ln.Called.runs(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), z9, w9)) & Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, ds, Nc.With(tx, Nc.Runs(l, own, e, es2), ty, sd, ck), Nc.Far.next(l, i), C.St.bs(w9), z9)>>>>

# LAW, open, of the kind
def Less.law(+q0: L.Deed, +n9: Nat) -> Type:
  @+bl: S.Blocks() -> @+nu: Lr.Nums -> @+y: Rt.Layout -> @+top: Nat -> @+two: Nat -> @+mk: Lw.Marks() -> @+q: Ss.Fix -> @+s0: Fl.Step -> @+r: U32 -> @+e0: U32 -> @+wd: Nat -> @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+most: Nat -> @+a0: S.All -> @+j0: N.Far -> @+b0: Mm.Buffers -> @+i: N.Far -> @+m1: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+s: S.Space -> @+vs: Vs() -> @+bs: Mm.Buffers -> @+u: Me.St -> @+tx: St.Ts() -> @+ty: St.Ts() -> @+sd: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+k: Nt.Wd -> @+z: S.Cpu -> @+b: Mm.Buffers -> @+m0: H.Mem() -> @+ks: H.Spots() -> @+hs: N.Halfs() -> @+ns: List<&2, S.Noted> -> @+ys: N.Halfs() -> @+j: Nat -> @+zh: S.Cpu -> @+wh: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+ws: Vs() -> @+v2: Mm.Buffers -> @+pg: Nat -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+k1: Nat -> @+e: Ss.Call -> @+w1: Nt.Wd -> @+m2: H.Mem() -> @+s2: S.Space -> @+zs: Gc.Tree -> @+t2: Mm.Buffers ->
    Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s) -> Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}) -> Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)) -> Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))) -> Fm.Deeds(q0, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) -> Wk.Turn(Blk.Of.machine(vs), Qs.At(l, two, bs), ws, v2) -> Go.Met(n9, N.Prog{bl, nu, y, top, two, mk}, q, pg, l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m0), s), z, b, N.Task.count(own, es, ns), s, Be.Mem(l, m0), ks, ys, zh, wh, hs, t, Qs.At(l, two, bs), last, ws, v2, z1, u1, k1, Mt.Pose{e, w1, m2, s2, zs}, t2) -> Bsp.Limit(l, q, ck, s2) -> Lc.Bound(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)) -> N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)) -> Out(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, ws, v2, pg, z1, u1, k1, e, w1, m2, s2, zs, t2)

def close(+h: L.Here, +x: Me.St, +u: Me.St, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +es2: List<&2, S.Entry>, +i: N.Far, +sb: Sk.Old(S.Entries.ids(es2), S.Entries.ids(es), cs), +bd: Lc.Bound(h), +run: L.Var(x, Ma.Run(), 1), +er: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.After.code(), L.Here.n(h), z) : Maybe<&2, Me.St>},
  +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +va: Ln.Called.vars(Lc.After.code(), h, z), +rn: Ln.Called.runs(h, z, w), th: Af.Then(h, cs, ds, Nc.With(tx, Nc.Runs(L.Here.l(h), own, e, es2), ty, sd, ck), i, C.St.bs(w), z), kn: M.Knows(L.Here.t(h)), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) -> Sk.Goes(h, x, u, Nc.With(tx, Nc.Runs(L.Here.l(h), own, c, es), ty, sd, ck), Some{cs}):
  (me, (gr, ((+o, +f), +op))) = th
  Fe.goes(h, x, u, z, w, cs, ds, tx, ty, sd, ck, own, c, e, es, es2, i, bd, run, er, on, sb, f, o, (me, (gr, (va, (rn, op)))), kn, halts, wants, shows)

def ended(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Vs(), +v2: Mm.Buffers, +pg: Nat, +z1: S.Cpu, +u1: Mm.Buffers, +k1: Nat, +e: Ss.Call, +w1: Nt.Wd, +m2: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +t2: Mm.Buffers, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +bd: Lc.Bound(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), kn: M.Knows(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), o: Out(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, ws, v2, pg, z1, u1, k1, e, w1, m2, s2, zs, t2)) -> Sk.Goes(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), Some{S.Cells{m1, shown, notes, ss}}):
  (+es2, (+z9, (+w9, (+ds, (+sb, (+er, (+on, ((+va, +rn), th)))))))) = o
  close(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, z9, w9, S.Cells{m1, shown, notes, ss}, ds, tx, ty, sd, ck, own, c, e, es, es2, Nc.Far.next(l, i), sb, bd, Go.run.of(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr)), er, on, va, rn, th, kn, halts, wants, shows)

# LEMMA
def ends(+q0: L.Deed, +n9: Nat, less: Less.law(q0, n9), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) -> Ow.Ends.law(q0, n9):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => ws => v2 => pg => z1 => u1 => k1 => e => w1 => m2 => s2 => zs => t2 => +gr => sr => go => wa => dq => tn => met => li => +bd => me => kn =>
    ended(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, ws, v2, pg, z1, u1, k1, e, w1, m2, s2, zs, t2, gr, bd, kn, halts, wants, shows, less(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, ws, v2, pg, z1, u1, k1, e, w1, m2, s2, zs, t2, gr, sr, go, wa, dq, tn, met, li, bd, me))
