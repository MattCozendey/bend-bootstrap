# A walk comes to the start of a function
# =======================================
#
# For ./lanes_hops_walk.bend. LEMMA arrives: where the model of ./lanes_follow.bend is before the first instruction of a function (At.start of ../../Link/proofs/ruled_ins_turns.bend), the lane beside it is there too (Begins of ./lanes_ways.bend), with what the walk carries.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../Link/proofs/writes.bend as Lw
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Re
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_at.bend as Ca
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/lane_start.bend as Ln
import ../../Link/proofs/lane_floor.bend as Fl
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Link/proofs/session.bend as Se
import ./lanes_mark_loop.bend as Ml
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_any.bend as Fa
import ./lanes_lists.bend as Lis
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_steps.bend as Ss
import ./lanes_scans.bend as Sc
import ./lanes_follow.bend as F
import ./lanes_follow_far.bend as Ff
import ./lanes_like.bend as L
import ./lanes_like_host.bend as Lh
import ./lanes_done_grow.bend as Dg
import ./lanes_ways.bend as Wy
import ./lanes_zero_host.bend as Zh
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Machine/proofs/host/awake.bend as Awk
import ../../Machine/proofs/host/live.bend as Lvv
import ../../Machine/proofs/tail.bend as Kn
import ./lanes_epoch.bend as Ep
import ../../../../Shared/proofs/num.bend as Nn
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_kept.bend as Hk

def start.word(+top: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +r0: {Me.Read(m, 0, 0) == Some{0} : Maybe<&2, U32>}, al: F.Alike(Nat.double(top), most, waits, m, v), cl: Ln.Slice(top, v)) -> S.Control.is(v, 0, 0):
  (em, (ws, _)) = al
  (sv, _) = cl
  Hb.read(Nat.double(top), F.Asked(v), waits, m, v, (L.of.like(Sl.Slice.size(Nat.double(top)), F.Asked(v), waits, m, v, ws), (em, sv)), 0, 0, {==}, r0)

def like.of(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, al: F.Alike(two, most, waits, m, v)) -> F.Pages.like(Md.Has.host(most), m, v):
  (_, (_, (l, _))) = al
  l

def slice.of(+host: Bool, +top: Nat, +v: Mm.Buffers, cl: Hb.Clean(host, top, v)) -> Ln.Slice(top, v):
  (s, _) = cl
  s

# the model knows its pages, and the word 0 says that nothing is asked
def told(+ev: I.Env, +st: I.St, +us: Hb.Ws(), +bank: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +waits: Bool, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), +al: F.Alike(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, m, v), +kn: Hk.Knows(Md.Has.host(I.Env.most(ev)), waits, m, v),
  h: H.SI(ev, H.Low(), bank, us, st, m)) -> Gc.And(Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1), Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2)):
  (((_, (+r0, _)), (_, ((_, (_, (+c1, (_, +c2)))), _))), _) = h
  %hm : Gc.And(Hb.Told(_, m, v, 34, 1), Hb.Told(_, m, v, 38, 2))
  Hk.told(Md.Has.host(I.Env.most(ev)), waits, I.Env.top(ev), m, v, I.St.pg(st), Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at())), start.word(I.Env.top(ev), I.Env.most(ev), waits, m, v, r0, al, slice.of(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v, cl)), cl, like.of(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, m, v, al), kn,
    (%Equal.sym(Bool, Md.Has.host(I.Env.most(ev)), Lr.Nums.has_host(I.Env.n(ev)), hm) : Ls.Counts(_, m, 1, 16n, I.St.pg(st)); c1), (%Equal.sym(Bool, Md.Has.host(I.Env.most(ev)), Lr.Nums.has_host(I.Env.n(ev)), hm) : Ls.Counts(_, m, 2, 18n, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))); c2))

def arrives.at(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Hb.Ws(), +q: Ck.Rule, +c: Nt.Ins, +bank: Bool, +at_f: U32, +m: Mm.Buffers, +v: Mm.Buffers, +waits: Bool, +z: S.Cpu, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool},
  +si: H.SI(ev, H.Low(), bank, us, st, m), +fit: Wr.Fit(q, ev, m), +ec: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, +pl: Lr.Place.at(I.Env.n(ev), f, at_f), +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), +al: F.Alike(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, m, v),
  +ez: {z == S.Cpu{U32.inc(at_f), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu}, t: Gc.And(Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1), Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2))) -> Wy.Begins(ev, st, f, us, z, v):
  (t1, t2) = t
  Hb.begins(ev, st, f, us, q, c, bank, at_f, m, v, waits, z, ep, si, fit, ec, pl, cl, al, t1, t2, ez)

# The variables of the model are those of the lane
# ------------------------------------------------

def cpu.at(z: S.Cpu, +left: U32, +run: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, o: Lvv.Other, h: S.Vars.cpu(Lvv.Vars(Kn.Kept{run, left, pc, fp, alt, sp, two, acc, m}, o), z)) -> {z == S.Cpu{pc, fp, alt, sp, acc} : S.Cpu}:
  match z o h:
    case S.Cpu{+a, +b, +c, +d, +e} Lvv.Other{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}}:
      %Equal.sym(U32, pc, a, K.some.inj(U32, pc, a, h1)) : {S.Cpu{a, b, c, d, e} == S.Cpu{_, fp, alt, sp, acc} : S.Cpu}
      %Equal.sym(U32, fp, b, K.some.inj(U32, fp, b, h2)) : {S.Cpu{a, b, c, d, e} == S.Cpu{a, _, alt, sp, acc} : S.Cpu}
      %Equal.sym(U32, alt, c, K.some.inj(U32, alt, c, h3)) : {S.Cpu{a, b, c, d, e} == S.Cpu{a, b, _, sp, acc} : S.Cpu}
      %Equal.sym(U32, sp, d, K.some.inj(U32, sp, d, h4)) : {S.Cpu{a, b, c, d, e} == S.Cpu{a, b, c, _, acc} : S.Cpu}
      %Equal.sym(U32, acc, e, K.some.inj(U32, acc, e, h5)) : {S.Cpu{a, b, c, d, e} == S.Cpu{a, b, c, d, _} : S.Cpu}
      {==}

# what the walk knows, at the buffers of the model
def Knows.at(+host: Bool, +waits: Bool, +v: Mm.Buffers, c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{_, +m, _, _}:
      Hk.Knows(host, waits, m, v)
    case _:
      Unit

def start.pc(+z: S.Cpu, +at_f: U32, +fp: Nat, +alt: Nat, e: {z == S.Cpu{U32.add(at_f, 1), U32.from_nat(fp), U32.from_nat(alt), 1, 4294967295} : S.Cpu}) -> {z == S.Cpu{U32.inc(at_f), Gr.U(fp), Gr.U(alt), 1, 4294967295} : S.Cpu}:
  %Nn.u32.from(fp) : {z == S.Cpu{U32.inc(at_f), _, Gr.U(alt), 1, 4294967295} : S.Cpu}
  %Nn.u32.from(alt) : {z == S.Cpu{U32.inc(at_f), U32.from_nat(fp), _, 1, 4294967295} : S.Cpu}
  %Equal.sym(U32, U32.inc(at_f), U32.add(at_f, 1), Ep.one.more(at_f)) : {z == S.Cpu{_, U32.from_nat(fp), U32.from_nat(alt), 1, 4294967295} : S.Cpu}
  e

def arrives.in(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Hb.Ws(), +q: Ck.Rule, +c: Nt.Ins, +cf: Md.Cfg, +z: S.Cpu, +v: Mm.Buffers, +waits: Bool, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +bank: Bool, +at_f: U32, +m: Mm.Buffers, +run: U32, +left: U32, +o: Lvv.Other, +b: Nat, +r: Md.Rest, +ec: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>},
  +e: {cf == Md.Cfg.on{Lvv.Vars(Kn.Kept{run, left, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m, b, r} : Md.Cfg}, +fit: Wr.Fit(q, ev, m), +pl: Lr.Place.at(I.Env.n(ev), f, at_f), +si: H.SI(ev, H.Low(), bank, us, st, m),
  +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), h: F.Meets(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, Md.Cfg.on{Lvv.Vars(Kn.Kept{run, left, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m, b, r}, z, v), +kn: Hk.Knows(Md.Has.host(I.Env.most(ev)), waits, m, v)) -> Wy.Begins(ev, st, f, us, z, v):
  ((_, (cp, _)), +al) = h
  arrives.at(ev, st, f, us, q, c, bank, at_f, m, v, waits, z, ep, hm, si, fit, ec, pl, cl, al, start.pc(z, at_f, Fr.Fp(1n, I.Env.top(ev), bank), Fr.Alt(1n, I.Env.top(ev), bank), cpu.at(z, left, run, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m, o, cp)),
    told(ev, st, us, bank, m, v, waits, hm, cl, al, kn, si))

# LEMMA
def arrives(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Hb.Ws(), +q: Ck.Rule, +c: Nt.Ins, +cf: Md.Cfg, +z: S.Cpu, +v: Mm.Buffers, +waits: Bool, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +ec: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>},
  s: Itq.At.start(q, f, us, ev, st, cf), +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), h: F.Meets(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, cf, z, v), kn: Knows.at(Md.Has.host(I.Env.most(ev)), waits, v, cf)) -> Wy.Begins(ev, st, f, us, z, v):
  (+m, (+gs, (+fit, (+bank, (+at_f, (+pl, (+si, (+up, (+left, (+b, (+ts, ((+o, +e), _)))))))))))) = s
  arrives.in(ev, st, f, us, q, c, cf, z, v, waits, ep, hm, bank, at_f, m, Bool.pick(U32, up, 1, 0), left, o, b, Md.Rest{ts, gs, I.Env.xs(ev), I.Env.qs(ev)}, ec, e, fit, pl, si, cl,
    (%e : F.Meets(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, _, z, v); h), (%e : Knows.at(Md.Has.host(I.Env.most(ev)), waits, v, _); kn))
