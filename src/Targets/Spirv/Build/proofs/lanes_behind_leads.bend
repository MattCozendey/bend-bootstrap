# The kinds pops and joins lead to a sure jump
# ============================================
#
# Heads.law(q): the head of the turn of the lane runs. It is open for all kinds alike (the walk makes this turn, so the walk has the head). LEMMA pops, LEMMA joins: then these kinds have Leads.law of ./lanes_behind_goes.bend.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_goes.bend as Go
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_lead.bend as Ld
import ./lanes_behind_low.bend as Lo
import ./lanes_behind_valued.bend as Va
import ./lanes_block.bend as Bl
import ./lanes_bulk.bend as Blk
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_step.bend as St
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_next_means.bend as Me2
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_quits_saves.bend as Qs
import ./lanes_saves_on.bend as So
import ./lanes_sees.bend as Se
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd
import ./lanes_words.bend as Lw

def Vs() -> Data:
  List<&2, U32>

# LAW, open
def Heads.law(+q0: L.Deed) -> Type:
  @+bl: S.Blocks() -> @+nu: Lr.Nums -> @+y: Rt.Layout -> @+top: Nat -> @+two: Nat -> @+mk: Lw.Marks() -> @+q: Ss.Fix -> @+s0: Fl.Step -> @+r: U32 -> @+e0: U32 -> @+wd: Nat -> @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+most: Nat -> @+a0: S.All -> @+j0: N.Far -> @+b0: Mm.Buffers -> @+i: N.Far -> @+m1: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+s: S.Space -> @+vs: Vs() -> @+bs: Mm.Buffers -> @+u: Me.St -> @+tx: St.Ts() -> @+ty: St.Ts() -> @+sd: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+k: Nt.Wd -> @+z: S.Cpu -> @+b: Mm.Buffers -> @+m0: H.Mem() -> @+ks: H.Spots() -> @+hs: N.Halfs() -> @+ns: List<&2, S.Noted> -> @+ys: N.Halfs() -> @+j: Nat -> @+zh: S.Cpu -> @+wh: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s) -> Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}) -> Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)) -> Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))) -> {L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == q0 : L.Deed} -> Me2.Low(own, es, Bl.Call.below(c)) -> Hp.Ex(Vs(), xs => Gt.Runs(Ks.Turn.head(), 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs), xs, Qs.At(l, two, bs)))

def noted.of(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), h: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{z, b, m0, ks, hs, ns, ys})) -> N.Noted.fine(ns, c, N.Entries.deep(es, S.Own.depth(own))):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{+f, _}}:
      f

def low.of(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +jz: {T.D(vs, G.Join()) == 0 : U32}, +sz: So.Sized(two, Qs.At(l, two, bs)), sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs)))) -> Me2.Low(own, es, Bl.Call.below(c)):
  Lo.low(own, c, k, es, ns, ys, So.Out(two, vs, Qs.At(l, two, bs)), two, Se.Cells.seen(S.Cells{m1, shown, notes, ss}, m0, ks), s, (%jz : S.Link.is(So.Out(two, vs, Qs.At(l, two, bs)), two, 21, _); Ns.six.join(two, vs, Qs.At(l, two, bs), Ns.written(two, vs, Qs.At(l, two, bs), sz))), noted.of(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, z, b, m0, ks, hs, ns, ys, sr), wa)

def heads.of(+kd: Nat, +n: U32, +vs: Vs(), +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +e: {vs == Gt.Lane.vars(vm, more) : Vs()}, +full: Gt.Full(vm), +ln: {List.length(&2, U32, vs) == 88n : Nat}, +se: V.Sees(vs, v, bs, start, size), +dd: Vd.Deeds(kd, n, Me.St{vs, bs}), h: Hp.Ex(Vs(), xs => Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v))) -> Hp.Ex(Vs(), xs => Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1))):
  match h:
    case Tuple{+xs, +hd}:
      (xs, (1, Va.heads(kd, n, vm, more, v, bs, start, size, xs, full, (%e : Tl.Long(Me.St{_, bs}); ln), (%e : V.Sees(_, v, bs, start, size); se), hd, (%e : Vd.Deeds(kd, n, Me.St{_, bs}); dd))))

def lead.of(+q0: L.Deed, +kd: Nat, heads: Heads.law(q0), +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +jz: {T.D(vs, G.Join()) == 0 : U32}, +dd: Vd.Deeds(kd, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +dq: {L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == q0 : L.Deed}) -> Go.Lead(Blk.Of.machine(vs), Qs.At(l, two, bs), own, c, es):
  match ln:
    case Tuple{Tuple{Tuple{+e, +f}, +len}, Tuple{Tuple{Tuple{+se, _}, Tuple{Tuple{_, +sz}, _}}, _}}:
      +lo = {low.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, jz, sz, sr, wa) : Me2.Low(own, es, Bl.Call.below(c))}
      (lo, heads.of(kd, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), vs, Blk.Of.machine(vs), Blk.Of.lane(vs), Qs.At(l, two, bs), bs, Ko.Start(l, two), Ko.Size(two), e, f, len, se, dd, heads(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, dq, lo)))

def long.of(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)) -> Tl.Long(Me.St{vs, bs}):
  match ln:
    case Tuple{Tuple{_, +len}, _}:
      len

def joins.at(heads: Heads.law(L.Deed.joins{}), +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +dq: {L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}) -> Go.Lead(Blk.Of.machine(vs), Qs.At(l, two, bs), own, c, es):
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  lead.of(L.Deed.joins{}, 5n, heads, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, Lo.joins(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), Vd.joins(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), ln, gr, sr, go, wa, dq)

def pops.at(heads: Heads.law(L.Deed.pops{}), +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +dq: {L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.pops{} : L.Deed}) -> Go.Lead(Blk.Of.machine(vs), Qs.At(l, two, bs), own, c, es):
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  lead.of(L.Deed.pops{}, 3n, heads, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, Lo.pops(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), Vd.pops(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), ln, gr, sr, go, wa, dq)

# LEMMA
def joins(heads: Heads.law(L.Deed.joins{})) -> Go.Leads.law(L.Deed.joins{}):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => sr => go => wa => dq => joins.at(heads, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, dq)

# LEMMA
def pops(heads: Heads.law(L.Deed.pops{})) -> Go.Leads.law(L.Deed.pops{}):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => sr => go => wa => dq => pops.at(heads, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, dq)
