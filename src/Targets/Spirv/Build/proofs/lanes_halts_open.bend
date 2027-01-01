# The kind halts, from what is open of it
# =======================================
#
# As ./lanes_behind_law.bend, but the turn is split by the word Join. When it is 0, the lane is not before the call beside, and the jump of the turn is one of its call: LEMMA lead gives what Leads.law of ./lanes_behind_goes.bend says.
# When it is not 0, that is false (Low), for the lane is at the enter of its offer: with Wish 2 a stop can be due there too (Due of ../../Machine/group.bend). Joined.law says these turns.
#
#   Joined.law  PREMISE, of this kind alone: the turns with Join
#   open        Open.law of ./lanes_behind_ground.bend
#   kind        Kind.law of ./lanes_stay_kind.bend, with Halt.law of ./lanes_inside_step.bend for a stop that comes behind a stop

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_all.bend as Tl
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_goes.bend as Go
import ./lanes_behind_ground.bend as Bg
import ./lanes_bulk.bend as Blk
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_lane.bend as L
import ./lanes_lane_named.bend as Ln
import ./lanes_main.bend as M
import ./lanes_meets.bend as Mt
import ./lanes_next_call.bend as Nc
import ./lanes_next_turn.bend as Nx
import ./lanes_now.bend as N
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lanes_block.bend as Bl
import ./lanes_holds.bend as H
import ./lanes_next_means.bend as Me2
import ./lanes_quits_saves.bend as Qs
import ./lanes_sprung.bend as Sp
import ./lanes_words.bend as Lw
import ./lanes_behind_leads.bend as Bls
import ./lanes_firm_turn.bend as Ft
import ./lanes_lane_call.bend as Lc
import ./lanes_halts_kind.bend as Ho2
import ./lanes_firm_leads.bend as Fl2
import ./lanes_turn_last.bend as Tl2
import ./lanes_steps.bend as T
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/group.bend as G
import ./lanes_inside_still.bend as Sl2
import ./lanes_behind_law.bend as Bl2

def Es() -> Data:
  List<&2, S.Entry>

def Vs() -> Data:
  List<&2, U32>

def firm.of(+n: U32, +x: Me.St, +jz: {T.D(C.St.vs(x), G.Join()) == 0 : U32}, h: Ho2.Firms(n, x)) -> Ft.Firms(n, x):
  (+a, (+b, +d)) = h
  (a, (b, (jz, d)))

# the facts of ./lanes_firm_turn.bend, when the lane is not before the call beside
def firm(+n: U32, +x: Me.St, +l: Tl2.Long(x), +h: Fm.Deeds(L.Deed.halts{}, n, x), +jz: {T.D(C.St.vs(x), G.Join()) == 0 : U32}) -> Ft.Firms(n, x):
  firm.of(n, x, jz, Ho2.firms(n, x, l, h))

def lead(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +dp: Fm.Deeds(L.Deed.halts{}, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), +jz: {T.D(C.St.vs(Me.St{vs, bs}), G.Join()) == 0 : U32}) -> Gc.And(Me2.Low(own, es, Bl.Call.below(c)), Sp.Sprung(zh, Qs.At(l, two, bs))):
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {Bls.long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl2.Long(Me.St{vs, bs})}
  +fa = {firm(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dp, jz) : Ft.Firms(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs})}
  Fl2.lead.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, fa, ln, sr, go, wa)

def turn(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +jz: {T.D(C.St.vs(Me.St{vs, bs}), G.Join()) == 0 : U32}, ri: M.Right(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}), me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)), +bd: Lc.Bound(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), +dq: Fm.Deeds(L.Deed.halts{}, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs)))) -> Sk.Goes(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), Some{S.Cells{m1, shown, notes, ss}}):
  (ri, (+bo, kn)) = ri
  Go.begun(L.Deed.halts{}, n9, big, nl1, nl, ml, Ho2.sure(), free, puts, trap, lim, halts, wants, shows, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, ri, me, bo, kn, bd, dq, gr, sr, go, wa, Go.above(own, c, es, zh, Qs.At(l, two, bs), lead(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, dq, jz)))

def call(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), h: L.Here, x: Me.St, +u: Me.St, cs: S.Cells, +i: N.Far, +xs: St.Ts(), +ys: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, at: Ah.At, now: Ah.Now, +k: Nt.Wd,
  +jz: {T.D(C.St.vs(x), G.Join()) == 0 : U32}, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}), +bd: I.Wide(h), +dq: Fm.Deeds(L.Deed.halts{}, L.Here.n(h), x), +gr: Bg.Ground(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, Blk.Of.machine(C.St.vs(x)), Bg.V0(h, x)),
  +wa: Cl.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, at, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Bg.V0(h, x)))) -> Sk.Goes(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, Some{cs}):
  match h x cs at now jz ri me bd dq gr sr go wa:
    case L.Here{N.Turn{N.Prog{+bl, +nu, +y, +top, +two, +mk}, +q, +s0, +r, +e0, +wd}, +d, +l, +w0, +most, +a0, +j0, +b0} Me.St{+vs, +bs} S.Cells{+m1, +shown, +notes, +ss} Ah.At{+z, +b, +m0, +ks, +hs, +ns, +ms} Ah.Now{+j, +zh, +wh, +t, +last} +jz ri me +bd +dq +gr +sr +go +wa:
      turn(n9, big, nl1, nl, ml, free, puts, trap, lim, halts, wants, shows, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, xs, ys, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ms, j, zh, wh, t, last, jz, ri, me, bd, dq, gr, sr, go, wa)

def way(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), odd: Bl2.Odd.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +jz: {T.D(C.St.vs(x), G.Join()) == 0 : U32}, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}), +bd: I.Wide(h), bo: L.Bounds(h), +dq: Fm.Deeds(L.Deed.halts{}, L.Here.n(h), x), +gr: Bg.Ground(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s), on: Bf.On(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> Sk.Goes(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, Some{cs}):
  match on:
    case Inl{Tuple{+at, Tuple{+now, Tuple{+k, Tuple{Tuple{+sr, _}, Tuple{+go, +wa}}}}}}:
      call(n9, big, nl1, nl, ml, free, puts, trap, lim, halts, wants, shows, h, x, u, cs, i, xs, ys, sd, ck, own, c, es, s, at, now, k, jz, ri, me, bd, dq, gr, sr, go, wa)
    case Inr{o}:
      odd(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, gr, o)

def named(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), odd: Bl2.Odd.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +ts: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +e: {ts == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, +jz: {T.D(C.St.vs(x), G.Join()) == 0 : U32}, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), S.All{ts, sd, ck}), +bd: I.Wide(h), bo: L.Bounds(h), +dq: Fm.Deeds(L.Deed.halts{}, L.Here.n(h), x), +gr: Bg.Ground(h, x, u, S.All{ts, sd, ck}, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, S.All{ts, sd, ck}, Some{cs}):
  +g2 = {(%e : Bg.Ground(h, x, u, S.All{_, sd, ck}, i, cs, xs, ys, own, c, es, s); gr) : Bg.Ground(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s)}
  %Equal.sym(St.Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), e) : Sk.Goes(h, x, u, S.All{_, sd, ck}, Some{cs})
  way(n9, big, nl1, nl, ml, free, puts, trap, odd, lim, halts, wants, shows, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, jz, ri, (%e : N.Means(I.Tn(h), S.All{_, sd, ck}); me), bd, bo, dq, g2, Bl2.on.of(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s, g2))

def opened(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), odd: Bl2.Odd.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +jz: {T.D(C.St.vs(x), G.Join()) == 0 : U32}, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: I.Wide(h), bo: L.Bounds(h), +dq: Fm.Deeds(L.Deed.halts{}, L.Here.n(h), x), +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, a, Some{cs}):
  match a me gr:
    case S.All{+ts, +sd, +ck} me +gr:
      named(n9, big, nl1, nl, ml, free, puts, trap, odd, lim, halts, wants, shows, h, x, u, i, cs, xs, ys, own, c, es, s, ts, sd, ck, Bl2.tasks.of(h, x, u, S.All{ts, sd, ck}, i, cs, xs, ys, own, c, es, s, gr), jz, ri, me, bd, bo, dq, gr)

# LAW, open. The lane is before the call beside, and a stop is due behind the jump
def Joined.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> Fm.Deeds(L.Deed.halts{}, L.Here.n(h), x) -> {U32.is_eq(T.D(C.St.vs(x), G.Join()), 0) == False{} : Bool} -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Sk.Goes(h, x, u, a, Some{cs})

def split.join(b: Bool, +n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), odd: Bl2.Odd.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), joined: Joined.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: I.Wide(h), bo: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == L.Deed.halts{} : L.Deed}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s), +f: {Fm.Firm(L.Here.n(h), x) == True{} : Bool}, +e: {U32.is_eq(T.D(C.St.vs(x), G.Join()), 0) == b : Bool}) -> Sk.Goes(h, x, u, a, Some{cs}):
  match b:
    case True{}:
      opened(n9, big, nl1, nl, ml, free, puts, trap, odd, lim, halts, wants, shows, h, x, u, a, i, cs, xs, ys, own, c, es, s, Q.eq.of(T.D(C.St.vs(x), G.Join()), 0, e), ri, me, bd, bo, (dq, f), gr)
    case False{}:
      joined(h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, (dq, f), e, gr)

def split(b: Bool, +n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), odd: Bl2.Odd.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), joined: Joined.law(), rest: Bl2.Rest.law(L.Deed.halts{}), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: I.Wide(h), bo: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == L.Deed.halts{} : L.Deed}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s), +e: {Fm.Firm(L.Here.n(h), x) == b : Bool}) -> Sk.Goes(h, x, u, a, Some{cs}):
  match b:
    case True{}:
      split.join(U32.is_eq(T.D(C.St.vs(x), G.Join()), 0), n9, big, nl1, nl, ml, free, puts, trap, odd, lim, halts, wants, shows, joined, h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, gr, e, {==})
    case False{}:
      rest(h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, e, gr)

# LEMMA
def open(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), odd: Bl2.Odd.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), joined: Joined.law(), rest: Bl2.Rest.law(L.Deed.halts{})) -> Bg.Open.law(L.Deed.halts{}):
  h => x => u => a => i => cs => xs => ys => own => c => es => s => ri => me => bd => bo => dq => gr => split(Fm.Firm(L.Here.n(h), x), n9, big, nl1, nl, ml, free, puts, trap, odd, lim, halts, wants, shows, joined, rest, h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, gr, {==})

# LEMMA
def kind(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.halts{}, n9), trap: Go.Trap.law(L.Deed.halts{}), odd: Bl2.Odd.law(L.Deed.halts{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), joined: Joined.law(), rest: Bl2.Rest.law(L.Deed.halts{}), stop: St.Halt.law(L.Deed.halts{})) -> Sk.Kind.law(L.Deed.halts{}):
  St.steps(L.Deed.halts{}, Bg.run(L.Deed.halts{}, open(n9, big, nl1, nl, ml, free, puts, trap, odd, lim, halts, wants, shows, joined, rest)), stop, Sl2.still())
