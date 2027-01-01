# The two laws on the head of the turn, for a kind whose jump is Firm
# ==================================================================
#
# As ./lanes_behind_leads.bend for the kinds pops and joins. LEMMAs leads and heads: Leads.law and Heads.law of ./lanes_behind_goes.bend for each kind q0 with the facts of ./lanes_firm_turn.bend, and so for calls and for notes.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_fetched.bend as Fe
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_goes.bend as Go
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_lead.bend as Ld
import ./lanes_block.bend as Bl
import ./lanes_bulk.bend as Blk
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_step.bend as St
import ./lanes_kinds.bend as Kd
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_next_means.bend as Me2
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_quits_saves.bend as Qs
import ./lanes_saves_on.bend as So
import ./lanes_sprung.bend as Sp
import ./lanes_state.bend as S
import ./lanes_turn_last.bend as Tl
import ./lanes_words.bend as Lw
import ./lanes_behind_leads.bend as Bls
import ./lanes_firm_facts.bend as Ff
import ./lanes_firm_turn.bend as Ft

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def code.up(+k: U32, +a: U32, +y: Me.St, +e: {a == Tl.D(y, Ma.Code()) : U32}, +h: La.V(C.St.vs(y), Ma.Code(), U32.and(k, 255)), +s: Sp.Springs(a)) -> Sp.Springs(U32.and(k, 255)):
  %Equal.trans(U32, a, Tl.D(y, Ma.Code()), U32.and(k, 255), e, Equal.cong(Mu(), U32, w => Maybe.default(&2, U32, w, 0), Me.At(U32, C.St.vs(y), Ma.Code(), 0), Some{U32.and(k, 255)}, h)) : Sp.Springs(_)
  s

def sprung.of(+v: Mm.Buffers, +bs: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +y: Me.St, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, +s: Sp.Springs(Tl.D(y, Ma.Code())), h: Fe.Told(bs, pc, C.St.vs(y))) -> Sp.Sprung(S.Cpu{pc, fp, alt, sp, acc}, v):
  match h:
    case Tuple{+k, Tuple{+r, +d}}:
      (k, ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(bs, 3), e) : {Maybe.bind(&2, Mm.Buffer, U32, _, z => Me.Read.of(z, pc)) == Some{k} : Mu()}; r), code.up(k, Tl.D(y, Ma.Code()), y, {==}, d, s)))

def spr.at(d: S.Cpu, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +su: {L.Is(N.Sure(), n, Kd.Fetched(n, Me.St{Gt.Lane.vars(vm, more), bs})) == True{} : Bool}, +cp: S.Vars.cpu(vm, d), h: Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, Me.St{Gt.Lane.vars(vm, more), bs}) == Some{y} : End()})) -> Sp.Sprung(d, v):
  match d cp h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} +cp Tuple{+y, +e}:
      +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
      sprung.of(v, bs, pc, fp, alt, sp, acc, y, Bls.same.three(Gt.Lane.vars(vm, more), v, bs, start, size, se), (%V.from(L.Fetch.code(), n, x, y, x, e) : Sp.Springs(Tl.D(_, Ma.Code())); Ff.springs(n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), su)),
        Fe.word(n, Gt.Lane.vars(vm, more), bs, pc, y, l, Bls.pc.of(vm, more, v, pc, fp, alt, sp, acc, cp), e))

def spr(+d: S.Cpu, +n: U32, +vs: Vs(), +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +e: {vs == Gt.Lane.vars(vm, more) : Vs()}, +se: V.Sees(vs, v, bs, start, size), +ln: {List.length(&2, U32, vs) == 88n : Nat}, +su: {L.Is(N.Sure(), n, Kd.Fetched(n, Me.St{vs, bs})) == True{} : Bool}, +cp: S.Vars.cpu(vm, d), +h: Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{y} : End()})) -> Sp.Sprung(d, v):
  spr.at(d, n, vm, more, v, bs, start, size, (%e : V.Sees(_, v, bs, start, size); se), (%e : Tl.Long(Me.St{_, bs}); ln), (%e : {L.Is(N.Sure(), n, Kd.Fetched(n, Me.St{_, bs})) == True{} : Bool}; su), cp,
    (%e : Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, Me.St{_, bs}) == Some{y} : End()}); h))

def heads.in(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +full: Gt.Full(vm), +ln: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), fa: Ft.Firms(n, Me.St{Gt.Lane.vars(vm, more), bs})) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  (+su, (+sp, _)) = fa
  Ff.heads(n, vm, more, v, bs, start, size, xs, full, ln, se, hd, sp, su)

def heads.of(+n: U32, +vs: Vs(), +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +e: {vs == Gt.Lane.vars(vm, more) : Vs()}, +full: Gt.Full(vm), +ln: {List.length(&2, U32, vs) == 88n : Nat}, +se: V.Sees(vs, v, bs, start, size), +fa: Ft.Firms(n, Me.St{vs, bs}), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v)) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  heads.in(n, vm, more, v, bs, start, size, full, (%e : Tl.Long(Me.St{_, bs}); ln), (%e : V.Sees(_, v, bs, start, size); se), xs, hd, (%e : Ft.Firms(n, Me.St{_, bs}); fa))

def lead.of(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +fa: Ft.Firms(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs)))) -> Gc.And(Me2.Low(own, es, Bl.Call.below(c)), Sp.Sprung(zh, Qs.At(l, two, bs))):
  match fa ln:
    case Tuple{+su, Tuple{_, Tuple{+jz, +fy}}} Tuple{Tuple{Tuple{+e, _}, +len}, Tuple{Tuple{Tuple{+se, _}, Tuple{Tuple{_, +sz}, _}}, _}}:
      (Bls.low.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, jz, sz, sr, wa), spr(zh, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), vs, Blk.Of.machine(vs), Blk.Of.lane(vs), Qs.At(l, two, bs), bs, Ko.Start(l, two), Ko.Size(two), e, se, len, su, Bls.cpu.of(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, Blk.Of.machine(vs), Qs.At(l, two, bs), go), fy))

def sure.of(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +fa: Ft.Firms(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs), xs, Qs.At(l, two, bs))) -> Hp.Ex(U32, x1 => Ld.Heads(Qs.At(l, two, bs), Blk.Of.machine(vs), xs, x1)):
  match ln:
    case Tuple{Tuple{Tuple{+e, +f}, +len}, Tuple{Tuple{Tuple{+se, _}, _}, _}}:
      heads.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), vs, Blk.Of.machine(vs), Blk.Of.lane(vs), Qs.At(l, two, bs), bs, Ko.Start(l, two), Ko.Size(two), e, f, len, se, fa, xs, hd)

def leads.at(+q0: L.Deed, facts: Ft.Facts(q0), +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +dp: Fm.Deeds(q0, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs})) -> Gc.And(Me2.Low(own, es, Bl.Call.below(c)), Sp.Sprung(zh, Qs.At(l, two, bs))):
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {Bls.long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  +fa = {facts(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dp) : Ft.Firms(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs})}
  lead.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, fa, ln, sr, go, wa)

# LEMMA
def leads(+q0: L.Deed, facts: Ft.Facts(q0)) -> Go.Leads.law(q0):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => sr => go => wa => dq => Go.above(own, c, es, zh, Qs.At(l, two, bs), leads.at(q0, facts, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, dq))

def heads.at(+q0: L.Deed, facts: Ft.Facts(q0), +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +dp: Fm.Deeds(q0, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs), xs, Qs.At(l, two, bs))) -> Hp.Ex(U32, x1 => Ld.Heads(Qs.At(l, two, bs), Blk.Of.machine(vs), xs, x1)):
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {Bls.long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  +fa = {facts(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dp) : Ft.Firms(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs})}
  sure.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, fa, ln, xs, hd)

# LEMMA
def heads(+q0: L.Deed, facts: Ft.Facts(q0)) -> Go.Heads.law(q0):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => _ => _ => _ => dq => xs => hd => heads.at(q0, facts, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr, dq, xs, hd)

# LEMMAs
def calls() -> Go.Leads.law(L.Deed.calls{}):
  leads(L.Deed.calls{}, n => x => l => h => Ft.calls(n, x, l, h))

def calls.sure() -> Go.Heads.law(L.Deed.calls{}):
  heads(L.Deed.calls{}, n => x => l => h => Ft.calls(n, x, l, h))

def notes() -> Go.Leads.law(L.Deed.notes{}):
  leads(L.Deed.notes{}, n => x => l => h => Ft.notes(n, x, l, h))

def notes.sure() -> Go.Heads.law(L.Deed.notes{}):
  heads(L.Deed.notes{}, n => x => l => h => Ft.notes(n, x, l, h))
