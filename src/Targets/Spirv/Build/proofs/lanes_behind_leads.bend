# The kinds pops and joins: a jump, and a sure one
# ================================================
#
# For Leads.law and Heads.law of ./lanes_behind_goes.bend. LEMMAs joins, pops: the instruction is a jump, and the lane is not at the enter of its own offer. LEMMAs joins.sure, pops.sure: the jump is sure behind the head.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_fetched.bend as Fe
import ./lanes_behind_firm.bend as Fm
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
import ./lanes_sees.bend as Se
import ./lanes_sprung.bend as Sp
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd
import ./lanes_words.bend as Lw

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The fetch runs
# --------------

def came.of(+n: U32, +m: End(), +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Kd.Of(L.Deed.ran(n, m), k)) -> Hp.Ex(Me.St, y => {m == Some{y} : End()}):
  match m:
    case None{}:
      Kd.both(Hp.Ex(Me.St, y => {None{} == Some{y} : End()}), L.Deed.plain{}, k, h, o)
    case Some{+y}:
      (y, {==})

def came.in(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(Kd.No(Kd.Fails(n, x)), Kd.Of(L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), k))) -> Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, x) == Some{y} : End()}):
  (_, b) = h
  came.of(n, L.Does(L.Fetch.code(), n, x), k, o, b)

def came(+n: U32, +x: Me.St, +d: L.Deed, +k: Nat, +e: {L.Deed.of(n, x) == d : L.Deed}, +m: Kd.Of(d, k), +o: {Nat.is_eq(0n, k) == False{} : Bool}) -> Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, x) == Some{y} : End()}):
  came.in(n, x, k, o, Kd.second(Kd.Fails(n, x), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), k, (%Equal.sym(L.Deed, L.Deed.of(n, x), d, e) : Kd.Of(_, k); m), o))

# The word at pc is the jump
# --------------------------

def low66(+ws: Vs(), +k: U32, +c: {T.D(ws, Ma.Code()) == 66 : U32}, +h: La.V(ws, Ma.Code(), U32.and(k, 255))) -> {U32.is_eq(U32.and(k, 255), 66) == True{} : Bool}:
  +e = {Equal.trans(U32, U32.and(k, 255), T.D(ws, Ma.Code()), 66, Equal.sym(U32, T.D(ws, Ma.Code()), U32.and(k, 255), Equal.cong(Mu(), U32, w => Maybe.default(&2, U32, w, 0), Me.At(U32, ws, Ma.Code(), 0), Some{U32.and(k, 255)}, h)), c) : {U32.and(k, 255) == 66 : U32}}
  %Equal.sym(U32, U32.and(k, 255), 66, e) : {U32.is_eq(_, 66) == True{} : Bool}
  {==}

def same.three(+vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, h: V.Sees(vs, v, bs, start, size)) -> {Mm.Buffers.at(v, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{_, Tuple{_, +w}}:
      K.p2.snd(Sc.Buffer.same(v, bs, 2), Sc.Buffer.same(v, bs, 3), K.p2.snd(Sc.Buffer.same(v, bs, 1), K.P2(Sc.Buffer.same(v, bs, 2), Sc.Buffer.same(v, bs, 3)), K.p2.snd({W.Size(v, 0) == Some{Gr.U(size)} : Mu()}, Sc.Shared.same(v, bs), K.p2.snd(Sc.Words.same(size, v, bs, start), K.P2({W.Size(v, 0) == Some{Gr.U(size)} : Mu()}, Sc.Shared.same(v, bs)), w))))

def sprung.of(+v: Mm.Buffers, +bs: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ws: Vs(), +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, +c: {T.D(ws, Ma.Code()) == 66 : U32}, h: Fe.Told(bs, pc, ws)) -> Sp.Sprung(S.Cpu{pc, fp, alt, sp, acc}, v):
  match h:
    case Tuple{+k, Tuple{+r, +d}}:
      (k, ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(bs, 3), e) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, pc)) == Some{k} : Mu()}; r), Inl{low66(ws, k, c, d)}))

def pc.of(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, h: S.Vars.cpu(vm, S.Cpu{pc, fp, alt, sp, acc})) -> La.V(Gt.Lane.vars(vm, more), Ma.Pc(), pc):
  (+a, _) = h
  Gt.wide.exp(Ma.V(Ma.Pc()), vm, more, v, pc, a)

def code.of(+kd: Nat, +n: U32, +x: Me.St, +y: Me.St, +e: {L.Does(L.Fetch.code(), n, x) == Some{y} : End()}, h: Vd.Deeds(kd, n, x)) -> {T.D(C.St.vs(y), Ma.Code()) == 66 : U32}:
  match h:
    case Tuple{_, Tuple{Tuple{+c, _}, _}}:
      %V.from(L.Fetch.code(), n, x, y, x, e) : {Vd.D(_, Ma.Code()) == 66 : U32}
      c

def spr.at(d: S.Cpu, +kd: Nat, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +dd: Vd.Deeds(kd, n, Me.St{Gt.Lane.vars(vm, more), bs}), +cp: S.Vars.cpu(vm, d), h: Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, Me.St{Gt.Lane.vars(vm, more), bs}) == Some{y} : End()})) -> Sp.Sprung(d, v):
  match d cp h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} +cp Tuple{+y, +e}:
      sprung.of(v, bs, pc, fp, alt, sp, acc, C.St.vs(y), same.three(Gt.Lane.vars(vm, more), v, bs, start, size, se), code.of(kd, n, Me.St{Gt.Lane.vars(vm, more), bs}, y, e, dd),
        Fe.word(n, Gt.Lane.vars(vm, more), bs, pc, y, l, pc.of(vm, more, v, pc, fp, alt, sp, acc, cp), e))

def spr(+d: S.Cpu, +kd: Nat, +n: U32, +vs: Vs(), +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +e: {vs == Gt.Lane.vars(vm, more) : Vs()}, +se: V.Sees(vs, v, bs, start, size), +ln: {List.length(&2, U32, vs) == 88n : Nat}, +dd: Vd.Deeds(kd, n, Me.St{vs, bs}), +cp: S.Vars.cpu(vm, d), +h: Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{y} : End()})) -> Sp.Sprung(d, v):
  spr.at(d, kd, n, vm, more, v, bs, start, size, (%e : V.Sees(_, v, bs, start, size); se), (%e : Tl.Long(Me.St{_, bs}); ln), (%e : Vd.Deeds(kd, n, Me.St{_, bs}); dd), cp,
    (%e : Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, Me.St{_, bs}) == Some{y} : End()}); h))

def cpu.of(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: Vs(), +v: Mm.Buffers, h: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, w, t, last}, vm, v)) -> S.Vars.cpu(vm, zh):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{Tuple{Tuple{+cp, _}, _}, _}}:
      cp

def noted.of(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), h: Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.At{z, b, m0, ks, hs, ns, ys})) -> N.Noted.fine(ns, c, N.Entries.deep(es, S.Own.depth(own))):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{+f, _}}:
      f

def low.of(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +jz: {T.D(vs, G.Join()) == 0 : U32}, +sz: So.Sized(two, Qs.At(l, two, bs)), sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs)))) -> Me2.Low(own, es, Bl.Call.below(c)):
  Lo.low(own, c, k, es, ns, ys, So.Out(two, vs, Qs.At(l, two, bs)), two, Se.Cells.seen(S.Cells{m1, shown, notes, ss}, m0, ks), s, (%jz : S.Link.is(So.Out(two, vs, Qs.At(l, two, bs)), two, 21, _); Ns.six.join(two, vs, Qs.At(l, two, bs), Ns.written(two, vs, Qs.At(l, two, bs), sz))), noted.of(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, z, b, m0, ks, hs, ns, ys, sr), wa)

def heads.of(+kd: Nat, +n: U32, +vs: Vs(), +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +e: {vs == Gt.Lane.vars(vm, more) : Vs()}, +full: Gt.Full(vm), +ln: {List.length(&2, U32, vs) == 88n : Nat}, +se: V.Sees(vs, v, bs, start, size), +dd: Vd.Deeds(kd, n, Me.St{vs, bs}), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v)) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  (1, Va.heads(kd, n, vm, more, v, bs, start, size, xs, full, (%e : Tl.Long(Me.St{_, bs}); ln), (%e : V.Sees(_, v, bs, start, size); se), hd, (%e : Vd.Deeds(kd, n, Me.St{_, bs}); dd)))

def lead.of(+q0: L.Deed, +kd: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +jz: {T.D(vs, G.Join()) == 0 : U32}, +dd: Vd.Deeds(kd, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), +fy: Hp.Ex(Me.St, o9 => {L.Does(L.Fetch.code(), L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == Some{o9} : End()}), ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs)))) -> Gc.And(Me2.Low(own, es, Bl.Call.below(c)), Sp.Sprung(zh, Qs.At(l, two, bs))):
  match ln:
    case Tuple{Tuple{Tuple{+e, _}, +len}, Tuple{Tuple{Tuple{+se, _}, Tuple{Tuple{_, +sz}, _}}, _}}:
      (low.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, jz, sz, sr, wa), spr(zh, kd, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), vs, Blk.Of.machine(vs), Blk.Of.lane(vs), Qs.At(l, two, bs), bs, Ko.Start(l, two), Ko.Size(two), e, se, len, dd, cpu.of(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, Blk.Of.machine(vs), Qs.At(l, two, bs), go), fy))

def sure.of(+kd: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +dd: Vd.Deeds(kd, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs), xs, Qs.At(l, two, bs))) -> Hp.Ex(U32, x1 => Ld.Heads(Qs.At(l, two, bs), Blk.Of.machine(vs), xs, x1)):
  match ln:
    case Tuple{Tuple{Tuple{+e, +f}, +len}, Tuple{Tuple{Tuple{+se, _}, _}, _}}:
      heads.of(kd, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), vs, Blk.Of.machine(vs), Blk.Of.lane(vs), Qs.At(l, two, bs), bs, Ko.Start(l, two), Ko.Size(two), e, f, len, se, dd, xs, hd)

def long.of(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)) -> Tl.Long(Me.St{vs, bs}):
  match ln:
    case Tuple{Tuple{_, +len}, _}:
      len

def joins.at(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +dp: Fm.Deeds(L.Deed.joins{}, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs})) -> Gc.And(Me2.Low(own, es, Bl.Call.below(c)), Sp.Sprung(zh, Qs.At(l, two, bs))):
  +dq = {K.p2.fst({L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}, {Fm.Firm(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == True{} : Bool}, dp) : {L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}}
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  lead.of(L.Deed.joins{}, 5n, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, Lo.joins(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), Vd.joins(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), came(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, L.Deed.joins{}, 5n, dq, {==}, {==}), ln, sr, go, wa)

# LEMMA
def joins() -> Go.Leads.law(L.Deed.joins{}):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => sr => go => wa => dq => Go.above(own, c, es, zh, Qs.At(l, two, bs), joins.at(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, dq))

def joins.in(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +dp: Fm.Deeds(L.Deed.joins{}, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs), xs, Qs.At(l, two, bs))) -> Hp.Ex(U32, x1 => Ld.Heads(Qs.At(l, two, bs), Blk.Of.machine(vs), xs, x1)):
  +dq = {K.p2.fst({L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}, {Fm.Firm(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == True{} : Bool}, dp) : {L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}}
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  sure.of(5n, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, Vd.joins(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), ln, xs, hd)

# LEMMA
def joins.sure() -> Go.Heads.law(L.Deed.joins{}):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => _ => _ => _ => dq => xs => hd => joins.in(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr, dq, xs, hd)

def pops.at(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +dp: Fm.Deeds(L.Deed.pops{}, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs})) -> Gc.And(Me2.Low(own, es, Bl.Call.below(c)), Sp.Sprung(zh, Qs.At(l, two, bs))):
  +dq = {K.p2.fst({L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.pops{} : L.Deed}, {Fm.Firm(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == True{} : Bool}, dp) : {L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.pops{} : L.Deed}}
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  lead.of(L.Deed.pops{}, 3n, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, Lo.pops(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), Vd.pops(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), came(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, L.Deed.pops{}, 3n, dq, {==}, {==}), ln, sr, go, wa)

# LEMMA
def pops() -> Go.Leads.law(L.Deed.pops{}):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => sr => go => wa => dq => Go.above(own, c, es, zh, Qs.At(l, two, bs), pops.at(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, gr, sr, go, wa, dq))

def pops.in(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +dp: Fm.Deeds(L.Deed.pops{}, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs), xs, Qs.At(l, two, bs))) -> Hp.Ex(U32, x1 => Ld.Heads(Qs.At(l, two, bs), Blk.Of.machine(vs), xs, x1)):
  +dq = {K.p2.fst({L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.pops{} : L.Deed}, {Fm.Firm(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == True{} : Bool}, dp) : {L.Deed.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) == L.Deed.pops{} : L.Deed}}
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  sure.of(3n, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, Vd.pops(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dq), ln, xs, hd)

# LEMMA
def pops.sure() -> Go.Heads.law(L.Deed.pops{}):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => _ => _ => _ => dq => xs => hd => pops.in(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr, dq, xs, hd)
