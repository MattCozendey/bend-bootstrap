# The law of a kind whose jump keeps the entries
# ==============================================
#
# ./lanes_behind_goes.bend has the pass that ends in the call itself. Odd.law(q): the same where the first lane still loads the words of its call, or gathers the offers of one. LEMMA open: then the kind has Open.law of ./lanes_behind_ground.bend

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

def Es() -> Data:
  List<&2, S.Entry>

def Odd.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> Fm.Deeds(q, L.Here.n(h), x) -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) ->
      Gc.Alt(Bf.Comes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)), Bf.Gathers(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> Sk.Goes(h, x, u, a, Some{cs})

# the call goes: every record by its parts
def call(+q0: L.Deed, +n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), leads: Go.Leads.law(q0), heads: Go.Heads.law(q0), free: Go.Free.law(n9), puts: Go.Puts.law(q0, n9), trap: Go.Trap.law(q0), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), h: L.Here, x: Me.St, +u: Me.St, cs: S.Cells, +i: N.Far, +xs: St.Ts(), +ys: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, at: Ah.At, now: Ah.Now, +k: Nt.Wd,
  ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}), +bd: I.Wide(h), +dq: Fm.Deeds(q0, L.Here.n(h), x), +gr: Bg.Ground(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s), +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, Blk.Of.machine(C.St.vs(x)), Bg.V0(h, x)),
  +wa: Cl.Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, at, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), Bg.V0(h, x)))) -> Sk.Goes(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, Some{cs}):
  match h x cs at now ri me bd dq gr sr go wa:
    case L.Here{N.Turn{N.Prog{+bl, +nu, +y, +top, +two, +mk}, +q, +s0, +r, +e0, +wd}, +d, +l, +w0, +most, +a0, +j0, +b0} Me.St{+vs, +bs} S.Cells{+m1, +shown, +notes, +ss} Ah.At{+z, +b, +m0, +ks, +hs, +ns, +ms} Ah.Now{+j, +zh, +wh, +t, +last} ri me +bd +dq +gr +sr +go +wa:
      Go.goes(q0, n9, big, nl1, nl, ml, leads, heads, free, puts, trap, lim, halts, wants, shows, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, xs, ys, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ms, j, zh, wh, t, last, ri, me, bd, dq, gr, sr, go, wa)

def way(+q0: L.Deed, +n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), leads: Go.Leads.law(q0), heads: Go.Heads.law(q0), free: Go.Free.law(n9), puts: Go.Puts.law(q0, n9), trap: Go.Trap.law(q0), odd: Odd.law(q0), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}), +bd: I.Wide(h), bo: L.Bounds(h), +dq: Fm.Deeds(q0, L.Here.n(h), x), +gr: Bg.Ground(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s), on: Bf.On(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x))) -> Sk.Goes(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, Some{cs}):
  match on:
    case Inl{Tuple{+at, Tuple{+now, Tuple{+k, Tuple{Tuple{+sr, _}, Tuple{+go, +wa}}}}}}:
      call(q0, n9, big, nl1, nl, ml, leads, heads, free, puts, trap, lim, halts, wants, shows, h, x, u, cs, i, xs, ys, sd, ck, own, c, es, s, at, now, k, ri, me, bd, dq, gr, sr, go, wa)
    case Inr{o}:
      odd(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, gr, o)

def on.of(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Bf.On(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x)):
  match gr:
    case Tuple{_, Tuple{_, Tuple{_, o}}}:
      o

def tasks.of(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}:
  match gr:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, e}}, _}}:
      e

def named(+q0: L.Deed, +n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), leads: Go.Leads.law(q0), heads: Go.Heads.law(q0), free: Go.Free.law(n9), puts: Go.Puts.law(q0, n9), trap: Go.Trap.law(q0), odd: Odd.law(q0), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +ts: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +e: {ts == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), S.All{ts, sd, ck}), +bd: I.Wide(h), bo: L.Bounds(h), +dq: Fm.Deeds(q0, L.Here.n(h), x), +gr: Bg.Ground(h, x, u, S.All{ts, sd, ck}, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, S.All{ts, sd, ck}, Some{cs}):
  +g2 = {(%e : Bg.Ground(h, x, u, S.All{_, sd, ck}, i, cs, xs, ys, own, c, es, s); gr) : Bg.Ground(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s)}
  %Equal.sym(St.Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), e) : Sk.Goes(h, x, u, S.All{_, sd, ck}, Some{cs})
  way(q0, n9, big, nl1, nl, ml, leads, heads, free, puts, trap, odd, lim, halts, wants, shows, h, x, u, i, cs, xs, ys, sd, ck, own, c, es, s, ri, (%e : N.Means(I.Tn(h), S.All{_, sd, ck}); me), bd, bo, dq, g2, on.of(h, x, u, S.All{Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys), sd, ck}, i, cs, xs, ys, own, c, es, s, g2))

def opened(+q0: L.Deed, +n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), leads: Go.Leads.law(q0), heads: Go.Heads.law(q0), free: Go.Free.law(n9), puts: Go.Puts.law(q0, n9), trap: Go.Trap.law(q0), odd: Odd.law(q0), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: I.Wide(h), bo: L.Bounds(h), +dq: Fm.Deeds(q0, L.Here.n(h), x), +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, a, Some{cs}):
  match a me gr:
    case S.All{+ts, +sd, +ck} me +gr:
      named(q0, n9, big, nl1, nl, ml, leads, heads, free, puts, trap, odd, lim, halts, wants, shows, h, x, u, i, cs, xs, ys, own, c, es, s, ts, sd, ck, tasks.of(h, x, u, S.All{ts, sd, ck}, i, cs, xs, ys, own, c, es, s, gr), ri, me, bd, bo, dq, gr)

# LAW, open, of the kind: its turns whose jump is not Firm (./lanes_behind_firm.bend). The kinds of a value for a frame have none
def Rest.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space -> 
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> {Fm.Firm(L.Here.n(h), x) == False{} : Bool} -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Sk.Goes(h, x, u, a, Some{cs})

def split(b: Bool, +q0: L.Deed, +n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), leads: Go.Leads.law(q0), heads: Go.Heads.law(q0), free: Go.Free.law(n9), puts: Go.Puts.law(q0, n9), trap: Go.Trap.law(q0), odd: Odd.law(q0), rest: Rest.law(q0), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space,
  ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: I.Wide(h), bo: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s), +e: {Fm.Firm(L.Here.n(h), x) == b : Bool}) -> Sk.Goes(h, x, u, a, Some{cs}):
  match b:
    case True{}:
      opened(q0, n9, big, nl1, nl, ml, leads, heads, free, puts, trap, odd, lim, halts, wants, shows, h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, (dq, e), gr)
    case False{}:
      rest(h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, e, gr)

# LEMMA
def open(+q0: L.Deed, +n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), leads: Go.Leads.law(q0), heads: Go.Heads.law(q0), free: Go.Free.law(n9), puts: Go.Puts.law(q0, n9), trap: Go.Trap.law(q0), odd: Odd.law(q0), rest: Rest.law(q0), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) -> Bg.Open.law(q0):
  h => x => u => a => i => cs => xs => ys => own => c => es => s => ri => me => bd => bo => dq => gr => split(Fm.Firm(L.Here.n(h), x), q0, n9, big, nl1, nl, ml, leads, heads, free, puts, trap, odd, rest, lim, halts, wants, shows, h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, gr, {==})
