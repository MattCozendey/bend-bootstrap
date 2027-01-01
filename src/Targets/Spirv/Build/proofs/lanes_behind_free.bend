# The turn behind a call touches no note
# ======================================
#
# Free.law of ./lanes_behind_goes.bend. The way from the call (./lanes_behind_last.bend) leads to this turn, and it is a turn with the wide rule of ./lanes_kept_behind.bend, or there was no fork. The notes are in the words of that rule (./lanes_behind_clean.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as Tg
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_alike.bend as Ak
import ./lanes_behind_clean.bend as Cn
import ./lanes_behind_goes.bend as Go
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_here.bend as Be
import ./lanes_behind_last.bend as Lst
import ./lanes_behind_lead.bend as Ld
import ./lanes_behind_open.bend as Bo
import ./lanes_behind_sees.bend as Bs
import ./lanes_behind_start.bend as Bst
import ./lanes_behind_sure.bend as Su
import ./lanes_behind_walk.bend as Wk
import ./lanes_block.bend as Bl
import ./lanes_bulk.bend as Blk
import ./lanes_follow_blind.bend as Fb
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_step.bend as St
import ./lanes_jump_rest.bend as Jr
import ./lanes_jump_tasks.bend as J
import ./lanes_kept_behind.bend as Kb
import ./lanes_live.bend as Liv
import ./lanes_main.bend as M
import ./lanes_meets.bend as Mt
import ./lanes_next_call.bend as Nc
import ./lanes_next_means.bend as Me2
import ./lanes_next_turn.bend as Nx
import ./lanes_now.bend as N
import ./lanes_over_run.bend as Ov
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_own_view.bend as O
import ./lanes_quits_saves.bend as Qs
import ./lanes_saves_on.bend as So
import ./lanes_says.bend as Sy
import ./lanes_since_flag.bend as Sf
import ./lanes_sprung.bend as Sp
import ./lanes_stands_now.bend as No
import ./lanes_stands_watch.bend as Wtr
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_words.bend as Lw

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# LEMMA: the variables of a place decide what a sure jump from it touches
def touches(+two: Nat, zh: S.Cpu, +w: Mm.Buffers, +vs: Vs(), +us: Vs(), f: Tr.From(two, vs, zh), +ag: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vs()}, +fu: Gt.Full(us), sp: Sp.Sprung(zh, w), r: Bs.Ran(vs, w)) -> {Bs.Touched(vs, w) == Bs.Touched(us, w) : Tg.Touches()}:
  match zh f sp r:
    case S.Cpu{+pc, _, _, _, _} Tuple{+f1, Tuple{Tuple{+hp, _}, _}} Tuple{+k, Tuple{+e, +s}} Tuple{+st, +run}:
      Ak.turn(vs, us, w, st, pc, k, ag, f1, fu, Ov.fits.full(vs, f1), hp, e, s, run)

def full(+two: Nat, +vs: Vs(), +zh: S.Cpu, f: Tr.From(two, vs, zh)) -> Gt.Full(vs):
  (f1, _) = f
  f1

# the turn touches no place of the notes
def Apart(+two: Nat, +zh: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space) -> Type:
  @+vs: Vs() -> Tr.From(two, vs, zh) -> Bs.Ran(vs, w) -> O.Frees(On.Notes(ys, n, s), Bs.Touched(vs, w))

def step(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +p: Bl.Where, +zh: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, +more: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +c: Cn.Clean(p), +e: {Nat.add(Os.Where.list(p), S.Watch.words()) == Jr.Base(s) : Nat}, +few: Cn.Few(ys, n), +sp: Sp.Sprung(zh, w), y: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, Kb.Rule(n9, x, p), N.Prog.two(g), zh, w, z1, u1)) -> Apart(N.Prog.two(g), zh, w, ys, n, s):
  match y:
    case Tuple{_, Tuple{+us, Tuple{+fu, Tuple{_, Tuple{+h, _}}}}}:
      +vs => +fv => +r =>
        %Equal.sym(Tg.Touches(), Bs.Touched(vs, w), Bs.Touched(us, w), touches(N.Prog.two(g), zh, w, vs, us, fv, Fb.agree(N.Prog.two(g), vs, us, zh, fv, fu), full(N.Prog.two(g), us, zh, fu), sp, r)) : O.Frees(On.Notes(ys, n, s), _)
        Cn.notes.at(ys, n9, x, p, Bs.Touched(us, w), n, s, c, h, few, e)

# as begin.there of ./lanes_behind_jump.bend: the other cases are no turn of such a jump
def there(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +p: Bl.Where, +zh: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, +c: Cn.Clean(p), +e: {Nat.add(Os.Where.list(p), S.Watch.words()) == Jr.Base(s) : Nat}, +few: Cn.Few(ys, n), +sp: Sp.Sprung(zh, w), +o0: S.Control.is(w, 0, 0), h: Nx.There(Kb.Rule(n9, x, p), last, g, x, l, d, cs, zh, w)) -> Apart(N.Prog.two(g), zh, w, ys, n, s):
  match h:
    case Inl{Inl{Tuple{+more, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+st, Tuple{+y, +a}}}}}}}}:
      step(n9, last, g, x, p, zh, w, ys, n, s, more, z1, u1, c, e, few, sp, y)
    case Inl{Inr{Tuple{+d3, Tuple{+y, Tuple{+z1, Tuple{+u1, Tuple{+gs, st}}}}}}}:
      Sp.bulk.not(Apart(N.Prog.two(g), zh, w, ys, n, s), N.Prog.two(g), zh, w, z1, u1, gs, d3, y, sp, st)
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inl{r}}}}}}}}}:
      Sp.ret.not(Apart(N.Prog.two(g), zh, w, ys, n, s), zh, w, sp, r)
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inr{r}}}}}}}}}:
      Sp.exit.not(Apart(N.Prog.two(g), zh, w, ys, n, s), zh, w, o0, sp, r)
    case Inr{Inr{Tuple{_, Tuple{+a, Tuple{+z1, Tuple{+u1, Tuple{+ks, Tuple{o, Tuple{t, Tuple{q, _}}}}}}}}}}:
      Sp.gives.not(Apart(N.Prog.two(g), zh, w, ys, n, s), N.Prog.two(g), z1, u1, Sp.hosts(a, N.Prog.two(g), z1, u1, zh, w, ks, o, t, sp), q)

# no forks, so no notes
def nil(ys: N.Halfs(), +hh: N.Halfs(), h: N.Halves.start(ys, hh), e: {hh == Nil{} : N.Halfs()}) -> {ys == Nil{} : N.Halfs()}:
  match ys h:
    case Nil{} _:
      {==}
    case Con{+y, +rest} Tuple{+zs, +f}:
      K.zero.succ({Con{y, rest} == Nil{} : N.Halfs()}, List.length(&2, N.Half, List.append(&2, N.Half, rest, zs)), Equal.cong(N.Halfs(), Nat, v => List.length(&2, N.Half, v), Nil{}, Con{y, List.append(&2, N.Half, rest, zs)}, Equal.trans(N.Halfs(), Nil{}, hh, Con{y, List.append(&2, N.Half, rest, zs)}, Equal.sym(N.Halfs(), hh, Nil{}, e), f)))

# what the way since the call shows, for some number of pages
def Found(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +s: S.Space, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Hp.Ex(Nat, pg => Lst.Res(n9, last, g, He.With(x, pg), l, Jr.Base(s), zh, w, hh))

def apart(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +s: S.Space, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +ys: N.Halfs(), +n: Nat, +few: Cn.Few(ys, n), +sp: Sp.Sprung(zh, w), +o0: S.Control.is(w, 0, 0), +st: N.Halves.start(ys, hh), h: Found(n9, last, g, x, l, s, zh, w, hh)) -> Apart(N.Prog.two(g), zh, w, ys, n, s):
  match h:
    case Tuple{+pg, Inl{+e}}:
      +vs => _ => _ =>
        %Equal.sym(N.Halfs(), ys, Nil{}, nil(ys, hh, st, e)) : O.Frees(On.Notes(_, n, s), Bs.Touched(vs, w))
        Unit{}
    case Tuple{+pg, Inr{Tuple{+d, Tuple{+cs, Tuple{+p, Tuple{Tuple{+e, +c}, +t}}}}}}:
      there(n9, last, g, He.With(x, pg), l, d, cs, p, zh, w, ys, n, s, c, e, few, sp, o0, t)

# the same in the words of the law
def free(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Words(), +ks: Spots(), +s: S.Space, +ys: N.Halfs(), +zh: S.Cpu, +w: Mm.Buffers, h: Apart(N.Prog.two(g), zh, w, ys, N.Task.count(own, es, ns), s)) -> Wk.Free(n9, last, g, x, l, own, c, es, ns, k, m, ks, s, ys, zh, w):
  +pg => +p => _ => +vs => +fv => +r => _ => _ => h(vs)(fv)(r)

# The way from the call
# ---------------------

def found.fd(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +j: Nat, +cs: S.Cells, +out: Mm.Buffers, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +sp: Fl.Step, +ts: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), +pg: Nat, h: Lst.Fd(n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), zh, w, hh)) -> Found(n9, last, g, x, l, s, zh, w, hh) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es):
  match h:
    case Inl{+a}:
      Bo.wrong(Found(n9, last, g, x, l, s, zh, w, hh) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), x, pg, sp, ts, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Inr{+b}:
      ((pg, b), q)

def found.on(rs: @+k: Nat -> Lst.All(k), +n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +j: Nat, +cs: S.Cells, +out: Mm.Buffers, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +sp: Fl.Step, +ts: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), +pg: Nat, +cw: S.Control.is(w, 0, 0), +b: Mt.Here(g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, Ht.Thin(l, m, ks, s)), h: Hp.Ex(Tr.Acts(), as => Sf.On(as, False{}, last, l, g, z, v0, zh, w, hh))) -> Found(n9, last, g, x, l, s, zh, w, hh) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es):
  match h:
    case Tuple{+as, Tuple{+a1, Tuple{+b1, +fl}}}:
      found.fd(n9, last, g, x, j, cs, out, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, sp, ts, ys, ss, ck, own, c, es, ns, k, lo, q, pg, Lst.walk(rs, n9, last, g, He.With(x, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, v0, Ht.Thin(l, m, ks, s), as, zh, w, hh, b, (a1, b1), fl, cw))

def found.at(rs: @+k: Nat -> Lst.All(k), +n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +j: Nat, +cs: S.Cells, +out: Mm.Buffers, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +sp: Fl.Step, +ts: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), +pg: Nat, +cw: S.Control.is(w, 0, 0), +sn: N.Since(j, l, g, z, v0, zh, w, last, hh), h: He.At(g, He.With(x, pg), l, c, k, m, s, Wtr.Trees(No.Kinds(own, c, es, ns)), z, v0, Ht.Thin(l, m, ks, s))) -> Found(n9, last, g, x, l, s, zh, w, hh) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es):
  match h:
    case Inl{+a}:
      Bo.wrong(Found(n9, last, g, x, l, s, zh, w, hh) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), x, pg, sp, ts, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, a, q)
    case Inr{+b}:
      found.on(rs, n9, last, g, x, j, cs, out, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, sp, ts, ys, ss, ck, own, c, es, ns, k, lo, q, pg, cw, b, Sf.of.since(j, l, g, z, v0, zh, w, last, hh, sn))

def found(rs: @+k: Nat -> Lst.All(k), +n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +j: Nat, +cs: S.Cells, +out: Mm.Buffers, +l: Nat, +n: Nat, +s: S.Space, +m: Words(), +ks: Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +sp: Fl.Step, +ts: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +lo: Me2.Low(own, es, Bl.Call.below(c)), q: Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es), +ld: Ld.Lead(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm), h: Be.Stands(g, x, cs, l, s, c, k, z, v0, ks, own, es, ns, ms, out, m)) -> Found(n9, last, g, x, l, s, zh, w, hh) & Bo.Means(x, sp, ts, ys, ss, ck, own, l, c, es):
  match ld h:
    case Tuple{Tuple{+sn, Tuple{+cw, +cv}}, _} Tuple{_, Tuple{+pg, +a}}:
      found.at(rs, n9, last, g, x, j, cs, out, l, n, s, m, ks, ms, z, v0, zh, w, hh, t, v, vm, sp, ts, ys, ss, ck, own, c, es, ns, k, lo, q, pg, cw, sn, a)

# The law
# -------

def found.of(rs: @+k: Nat -> Lst.All(k), +n9: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, +lo: Me2.Low(own, es, Bl.Call.below(c)), +hd: Sp.Sprung(zh, Qs.At(l, two, bs)), ri: Liv.Right(bl, s0), me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)) & S.Call.suits(bl, c)) -> Found(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, s, zh, wh, hs) & Bo.Means(q, s0, tx, ty, sd, ck, own, l, c, es):
  (me, +tt) = me
  found(rs, n9, last, N.Prog{bl, nu, y, top, two, mk}, q, j, S.Cells{m1, shown, notes, ss}, So.Out(two, vs, Qs.At(l, two, bs)), l, N.Task.count(own, es, ns), s, Be.Mem(l, m0), ks, ys, z, b, zh, wh, hs, t, Qs.At(l, two, bs), Blk.Of.machine(vs), s0, tx, ty, sd, ck, own, c, es, ns, k, lo, Wk.means(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), tx, ty, own, l, c, es, {==}, eb, ri, me),
    Go.lead.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), sr, go, hd),
    Bst.start(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s, k, z, b, m0, ks, hs, ns, ys, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), tt, Go.sized.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), Go.state.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), Go.space.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), sr, go, wa))

def unsprung(+l: Nat, +n: Nat, +s: S.Space, +j: Nat, +last: Bool, +g: N.Prog, +ks: H.Spots(), +ms: N.Halfs(), +z: S.Cpu, +v0: Mm.Buffers, +zh: S.Cpu, +w: Mm.Buffers, +hh: N.Halfs(), +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), ld: Ld.Lead(j, last, g, l, n, s, ks, ms, z, v0, zh, w, hh, t, v, vm)) -> Gc.And(S.Control.is(w, 0, 0), Sp.Sprung(zh, w)):
  match ld:
    case Tuple{Tuple{_, Tuple{+cw, _}}, Tuple{Tuple{+se, _}, Tuple{_, +hs}}}:
      (cw, Su.sprung.to(zh, v, w, Su.code(l, N.Prog.layout(g), ks, ms, n, s, N.Prog.two(g), last, w, t, v, se), hs))

def few(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, +z: S.Cpu, +b: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +now: Ah.Now, +vm: Vs(), +v: Mm.Buffers, h: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ys}, now, vm, v)) -> Cn.Few(ys, N.Task.count(own, es, ns)):
  match g now h:
    case N.Prog{_, _, _, _, _, _} Ah.Now{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{_, +f}, _}}}:
      f

def Started(at: Ah.At) -> Data:
  match at:
    case Ah.At{_, _, _, _, +hs, _, +ys}:
      N.Halves.start(ys, hs)

def begins(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +at: Ah.At, h: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, cs, s, at)) -> Started(at):
  match at h:
    case Ah.At{_, _, _, _, _, _, _} Tuple{_, Tuple{_, +a}}:
      a

# LAW: Free.law of ./lanes_behind_goes.bend with two premises more, which it gives back: a wrong run of c is then none. For all kinds
def Goal(+n9: Nat) -> Type:
  @+bl: S.Blocks() -> @+nu: Lr.Nums -> @+y: Rt.Layout -> @+top: Nat -> @+two: Nat -> @+mk: Lw.Marks() -> @+q: Ss.Fix -> @+s0: Fl.Step -> @+r: U32 -> @+e0: U32 -> @+wd: Nat -> @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+most: Nat -> @+a0: S.All -> @+j0: N.Far -> @+b0: Mm.Buffers -> @+i: N.Far -> @+m1: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+s: S.Space -> @+vs: Vs() -> @+bs: Mm.Buffers -> @+u: Me.St -> @+tx: St.Ts() -> @+ty: St.Ts() -> @+sd: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+k: Nt.Wd -> @+z: S.Cpu -> @+b: Mm.Buffers -> @+m0: H.Mem() -> @+ks: H.Spots() -> @+hs: N.Halfs() -> @+ns: List<&2, S.Noted> -> @+ys: N.Halfs() -> @+j: Nat -> @+zh: S.Cpu -> @+wh: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s) -> Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}) -> Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)) -> Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))) -> Me2.Low(own, es, Bl.Call.below(c)) -> Sp.Sprung(zh, Qs.At(l, two, bs)) -> Liv.Right(bl, s0) -> N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)) -> (Wk.Free(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, own, c, es, ns, k, Be.Mem(l, m0), ks, s, ys, zh, wh) & Wk.Free(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, own, c, es, ns, k, Be.Mem(l, m0), ks, s, ys, zh, wh)) & (Liv.Right(bl, s0) & N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)))

def both(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, +lo: Me2.Low(own, es, Bl.Call.below(c)), +hd: Sp.Sprung(zh, Qs.At(l, two, bs)), +n9: Nat, +f: Found(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, s, zh, wh, hs), +fe: Cn.Few(ys, N.Task.count(own, es, ns)), +sh: N.Halves.start(ys, hs), cs: Gc.And(S.Control.is(wh, 0, 0), Sp.Sprung(zh, wh))) -> Wk.Free(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, own, c, es, ns, k, Be.Mem(l, m0), ks, s, ys, zh, wh) & Wk.Free(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, own, c, es, ns, k, Be.Mem(l, m0), ks, s, ys, zh, wh):
  (+cw, +sp) = cs
  (free(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, own, c, es, ns, k, Be.Mem(l, m0), ks, s, ys, zh, wh, apart(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, s, zh, wh, hs, ys, N.Task.count(own, es, ns), fe, sp, cw, sh, f)),
    free(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, own, c, es, ns, k, Be.Mem(l, m0), ks, s, ys, zh, wh, apart(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, s, zh, wh, hs, ys, N.Task.count(own, es, ns), fe, sp, cw, sh, f)))

def back(+bl: S.Blocks(), +q: Ss.Fix, +s0: Fl.Step, +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +r: U32, +e0: U32, +wd: Nat, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, h: Bo.Means(q, s0, tx, ty, sd, ck, own, l, c, es)) -> Liv.Right(bl, s0) & N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)):
  %Equal.sym(S.Blocks(), bl, Ss.Fix.bs(q), eb) : Liv.Right(_, s0) & J.Means(_, s0, Me2.All(tx, ty, sd, ck, own, l, c, es))
  h

def given(+n9: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, +lo: Me2.Low(own, es, Bl.Call.below(c)), +hd: Sp.Sprung(zh, Qs.At(l, two, bs)), h: Found(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, s, zh, wh, hs) & Bo.Means(q, s0, tx, ty, sd, ck, own, l, c, es)) -> (Wk.Free(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, own, c, es, ns, k, Be.Mem(l, m0), ks, s, ys, zh, wh) & Wk.Free(n9, last, N.Prog{bl, nu, y, top, two, mk}, q, l, own, c, es, ns, k, Be.Mem(l, m0), ks, s, ys, zh, wh)) & (Liv.Right(bl, s0) & N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck))):
  (+f, me) = h
  (both(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, eb, lo, hd, n9, f, few(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, z, b, m0, ks, hs, ns, ys, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs), go), begins(bl, nu, y, top, two, mk, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, sr),
    unsprung(l, N.Task.count(own, es, ns), s, j, last, N.Prog{bl, nu, y, top, two, mk}, ks, ys, z, b, zh, wh, hs, t, Qs.At(l, two, bs), Blk.Of.machine(vs),
      Go.lead.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), sr, go, hd))),
    back(bl, q, s0, nu, y, top, two, mk, r, e0, wd, tx, ty, sd, ck, own, l, c, es, eb, me))

# LEMMA
def frees(rs: @+k: Nat -> Lst.All(k), +n9: Nat) -> Goal(n9):
  +bl => +nu => +y => +top => +two => +mk => +q => +s0 => +r => +e0 => +wd => +d => +l => +w0 => +most => +a0 => +j0 => +b0 => +i => +m1 => +shown => +notes => +ss => +s => +vs => +bs => +u => +tx => +ty => +sd => +ck => +own => +c => +es => +k => +z => +b => +m0 => +ks => +hs => +ns => +ys => +j => +zh => +wh => +t => +last => +gr => +sr => +go => +wa => +lo => +hd => ri => me =>
    given(n9, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, Go.blocks.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), lo, hd, found.of(rs, n9, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, Go.blocks.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), lo, hd, ri, Bst.suits(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), tx, ty, own, l, c, es, {==}, me)))
