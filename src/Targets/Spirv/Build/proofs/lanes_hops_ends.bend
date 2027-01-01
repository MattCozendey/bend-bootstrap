# A walk comes to the end of the run
# ==================================
#
# For ./lanes_hops_walk.bend. LEMMA returns: where the model of ./lanes_follow.bend is before the return of the run, the lane beside it is there too, with the same word in its operand (Returns of ./lanes_ways.bend).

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
import ../../Link/proofs/ruled_control.bend as Ctq
import ../../Link/proofs/ruled_ins_hop.bend as Hq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/block.bend as Lb
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/awake.bend as Awk
import ../../Machine/proofs/host/live.bend as Lvv
import ../../Machine/proofs/tail.bend as Kn
import ./lanes_scans.bend as Lsc
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_kept.bend as Hk
import ../../../../Shared/proofs/num.bend as Nn
import ./lanes_mark_out.bend as Mo
import ./lanes_hops_off.bend as Ho
import ./lanes_hops_arrive.bend as Ha

# The operand
# -----------

def slot(+t32: U32, +two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Hb.Ctl(two, a, ww, m, v), +i: U32, +lo: U32, +hi: U32, +l: My.Yes(My.Loads.in(t32, i)), h: W.Holds(m, 0, i, lo, hi)) -> W.Holds(v, 0, i, lo, hi):
  (x, y) = h
  (Hb.read(two, a, ww, m, v, c, i, lo, Ho.off(i, a, ww, K.and.l(My.Reads(i), My.Under(t32, i), K.and.l(My.Reads.in(t32, i), My.Reads.in(t32, U32.add(i, 1)), l))), x),
    Hb.read(two, a, ww, m, v, c, U32.add(i, 1), hi, Ho.off(U32.add(i, 1), a, ww, K.and.l(My.Reads(U32.add(i, 1)), My.Under(t32, U32.add(i, 1)), K.and.r(My.Reads.in(t32, i), My.Reads.in(t32, U32.add(i, 1)), l))), y))

def one(+t32: U32, +two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Hb.Ctl(two, a, ww, m, v), +i: U32, +x: U32, +l: My.Yes(My.Loads.in(t32, i)), h: {Me.Read(m, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v, 0, i) == Some{x} : Maybe<&2, U32>}:
  Hb.read(two, a, ww, m, v, c, i, x, Ho.off(i, a, ww, K.and.l(My.Reads(i), My.Under(t32, i), K.and.l(My.Reads.in(t32, i), My.Reads.in(t32, U32.add(i, 1)), l))), h)

def long(+m: Mm.Buffers, +v: Mm.Buffers, +l: N.Longer(m, v, 1), +i: U32, +lo: U32, +hi: U32, h: W.Holds(m, 1, i, lo, hi)) -> W.Holds(v, 1, i, lo, hi):
  (x, y) = h
  (Lsc.longer(1, m, v, l, i, lo, x), Lsc.longer(1, m, v, l, U32.add(i, 1), hi, y))

def value(+ru: Qr.Rule, +t32: U32, r: Cd.Ref, +n: Lr.Nums, +lo: U32, +hi: U32, +two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +fp: Nat, +c: Hb.Ctl(two, a, ww, m, v), +l1: N.Longer(m, v, 1), h: Ctq.RefVal(ru, t32, r, n, lo, hi, m, fp)) -> Ct.RefVal(t32, r, n, lo, hi, v, fp):
  match r h:
    case Cd.Ref.local{+j} Tuple{hf, Tuple{Tuple{h6, +hl}, hh}}:
      (hf, ((h6, hl), slot(t32, two, a, ww, m, v, c, Ls.At(Nat.add(j, fp)), lo, hi, hl, hh)))
    case Cd.Ref.const{_, _} h0:
      h0
    case Cd.Ref.cell{+j, +k} Tuple{+p, Tuple{hf, Tuple{Tuple{h6, +hl}, Tuple{hk, Tuple{hp, Tuple{hh, _}}}}}}:
      (p, (hf, ((h6, hl), (hk, (one(t32, two, a, ww, m, v, c, Ls.At(Nat.add(j, fp)), p, hl, hp), long(m, v, l1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)), lo, hi, hh))))))
    case Cd.Ref.reg{+i} Tuple{hf, Tuple{Tuple{h6, +hl}, hh}}:
      (hf, ((h6, hl), slot(t32, two, a, ww, m, v, c, Ls.At(U32.to_nat(i)), lo, hi, hl, hh)))
    case Cd.Ref.any{} h0:
      h0

def operand(+ru: Qr.Rule, +t32: U32, +r: Cd.Ref, +n: Lr.Nums, +w: Nt.Wd, +two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +fp: Nat, +c: Hb.Ctl(two, a, ww, m, v), +l1: N.Longer(m, v, 1), h: Ctq.RefHolds(ru, t32, r, n, w, m, fp)) -> Ct.RefHolds(t32, r, n, w, v, fp):
  (+lo, (+hi, (e0, x))) = h
  (lo, (hi, (e0, value(ru, t32, r, n, lo, hi, two, a, ww, m, v, fp, c, l1, x))))

# The state
# ---------

def stands(+ev: I.Env, +st: I.St, +us: Hb.Ws(), +bank: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +a: Bool, +ww: Bool, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +c: Hb.Ctl(Nat.double(I.Env.top(ev)), a, ww, m, v), +l1: N.Longer(m, v, 1), +l2: N.Longer(m, v, 2), +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, +e2: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()},
  cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), t: Gc.And(Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1), Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2)), h: K.P2(Ln.Stands(ev, st, m), Ls.Words(us, I.Env.n(ev), m, 0, Fr.Fp(1n, I.Env.top(ev), bank)))) -> H.SI(ev, H.Low(), bank, Nil{}, st, Wy.One(v)):
  (+sv, (v5, (pa, p2))) = cl
  (t1, t2) = t
  (hs, _) = h
  Ln.state(ev, st, Wy.One(v), bank, Nil{}, Hb.stands.one(ev, st, v, a, ww, m, ep, c, l1, l2, e3, e2, Hb.paged.any(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v, pa), p2, t1, t2, sv, v5, hs), Unit{})

def size.of(+top: Nat, +v: Mm.Buffers, s: Ln.Slice(top, v)) -> K.P2({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(Nat.double(top)))} : Maybe<&2, U32>}, {Nm.fits(Nu.n30(), Sl.Slice.size(Nat.double(top))) == True{} : Bool}):
  s

def state(+ev: I.Env, +st: I.St, +us: Hb.Ws(), +bank: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +waits: Bool, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +sv: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(Nat.double(I.Env.top(ev))))} : Maybe<&2, U32>}, +sf: {Nm.fits(Nu.n30(), Sl.Slice.size(Nat.double(I.Env.top(ev)))) == True{} : Bool}, +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v),
  +al: F.Alike(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, m, v), +kn: Hk.Knows(Md.Has.host(I.Env.most(ev)), waits, m, v), +si: H.SI(ev, H.Low(), bank, us, st, m)) -> H.SI(ev, H.Low(), bank, Nil{}, st, Wy.One(v)):
  (+em, (+ws, (_, (+l1, (+l2, (+e3, +e2)))))) = al
  stands(ev, st, us, bank, m, v, F.Asked(v), waits, ep, (L.of.like(Sl.Slice.size(Nat.double(I.Env.top(ev))), F.Asked(v), waits, m, v, ws), (em, sv)), l1, l2, e3, e2, cl, Ha.told(ev, st, us, bank, m, v, waits, hm, cl, al, kn, si), Ln.stays(ev, st, m, bank, us, (em, sf), si))

def ctl(+top: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, al: F.Alike(Nat.double(top), most, waits, m, v), s: Ln.Slice(top, v)) -> Hb.Ctl(Nat.double(top), F.Asked(v), waits, m, v):
  (em, (ws, _)) = al
  (sv, _) = s
  (L.of.like(Sl.Slice.size(Nat.double(top)), F.Asked(v), waits, m, v, ws), (em, sv))

def longer(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, al: F.Alike(two, most, waits, m, v)) -> Gc.And(N.Longer(m, v, 1), {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}):
  (_, (_, (_, (l1, (_, (e3, _)))))) = al
  (l1, e3)

def returns.at(+nr: Ck.Rule, +ev: I.Env, +f: Nt.Fn, +st: I.St, +w: Nt.Wd, +bank: Bool, +us: Hb.Ws(), +pc: U32, +kc: U32, +re: Cd.Ref, +xs: List<&2, Cd.Instr>, +m: Mm.Buffers, +v: Mm.Buffers, +z: S.Cpu, +waits: Bool, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v),
  +al: F.Alike(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, m, v), +kn: Hk.Knows(Md.Has.host(I.Env.most(ev)), waits, m, v), +si: H.SI(I.Env.at(ev, f), H.Low(), bank, us, st, m), +bl: Lb.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, I.Env.n(I.Env.at(ev, f)), m, pc, kc),
  +rh: Ctq.RefHolds(Iq.Host(nr), I.Env.two(ev), re, I.Env.n(I.Env.at(ev, f)), w, m, Fr.Fp(1n, I.Env.top(ev), bank)), +ez: {z == S.Cpu{pc, Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu}, s: Ln.Slice(I.Env.top(ev), v), l: Gc.And(N.Longer(m, v, 1), {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>})) -> Wy.Returns(ev, st, w, z, v):
  (+sv, +sf) = s
  (+l1, +e3) = l
  (bank, (pc, (f, (Nil{}, (kc, (re, (xs, (ez, (state(I.Env.at(ev, f), st, us, bank, m, v, waits, ep, Mo.host.in(ev, f, hm), sv, sf, cl, al, kn, si),
    (Lb.block.same3(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, I.Env.n(I.Env.at(ev, f)), m, v, pc, kc, e3, bl),
      operand(Iq.Host(nr), I.Env.two(ev), re, I.Env.n(I.Env.at(ev, f)), w, Nat.double(I.Env.top(ev)), F.Asked(v), waits, m, v, Fr.Fp(1n, I.Env.top(ev), bank), ctl(I.Env.top(ev), I.Env.most(ev), waits, m, v, al, (sv, sf)), l1, rh)))))))))))

def last.pc(+z: S.Cpu, +pc: U32, +fp: Nat, +alt: Nat, e: {z == S.Cpu{pc, U32.from_nat(fp), U32.from_nat(alt), 1, 4294967295} : S.Cpu}) -> {z == S.Cpu{pc, Gr.U(fp), Gr.U(alt), 1, 4294967295} : S.Cpu}:
  %Nn.u32.from(fp) : {z == S.Cpu{pc, _, Gr.U(alt), 1, 4294967295} : S.Cpu}
  %Nn.u32.from(alt) : {z == S.Cpu{pc, U32.from_nat(fp), _, 1, 4294967295} : S.Cpu}
  e

def returns.in(+nr: Ck.Rule, +ev: I.Env, +f: Nt.Fn, +st: I.St, +w: Nt.Wd, +bank: Bool, +us: Hb.Ws(), +pc: U32, +kc: U32, +re: Cd.Ref, +xs: List<&2, Cd.Instr>, +m: Mm.Buffers, +v: Mm.Buffers, +z: S.Cpu, +waits: Bool, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), +run: U32, +left: U32, +o: Lvv.Other, +b: Nat, +r: Md.Rest,
  +si: H.SI(I.Env.at(ev, f), H.Low(), bank, us, st, m), +bl: Lb.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, I.Env.n(I.Env.at(ev, f)), m, pc, kc), +rh: Ctq.RefHolds(Iq.Host(nr), I.Env.two(ev), re, I.Env.n(I.Env.at(ev, f)), w, m, Fr.Fp(1n, I.Env.top(ev), bank)),
  h: F.Meets(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, Md.Cfg.on{Lvv.Vars(Kn.Kept{run, left, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m, b, r}, z, v), +kn: Hk.Knows(Md.Has.host(I.Env.most(ev)), waits, m, v)) -> Wy.Returns(ev, st, w, z, v):
  ((_, (cp, _)), +al) = h
  returns.at(nr, ev, f, st, w, bank, us, pc, kc, re, xs, m, v, z, waits, ep, hm, cl, al, kn, si, bl, rh,
    last.pc(z, pc, Fr.Fp(1n, I.Env.top(ev), bank), Fr.Alt(1n, I.Env.top(ev), bank), Ha.cpu.at(z, left, run, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m, o, cp)),
    Ha.slice.of(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v, cl), longer(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, m, v, al))

# LEMMA
def returns(+nr: Ck.Rule, +ev: I.Env, +w: Nt.Wd, +s: Nt.State, +cf: Md.Cfg, +z: S.Cpu, +v: Mm.Buffers, +waits: Bool, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, l: Itq.Lands(nr, w, s, ev, cf), +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), h: F.Meets(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, cf, z, v), kn: Ha.Knows.at(Md.Has.host(I.Env.most(ev)), waits, v, cf)) -> Wy.Returns(ev, Itq.St.of(s), w, z, v):
  (+f, (+m, (+gs, (+bank, (+us, (+pc, (+kc, (+re, (+xs, (+si, (+bl, (+rh, (+up, (+left, (+b, (+ts, ((+o, +e), _))))))))))))))))) = l
  returns.in(nr, ev, f, Itq.St.of(s), w, bank, us, pc, kc, re, xs, m, v, z, waits, ep, hm, cl, Bool.pick(U32, up, 1, 0), left, o, b, Md.Rest{ts, gs, I.Env.xs(ev), I.Env.qs(ev)}, si, bl, rh, (%e : F.Meets(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, _, z, v); h), (%e : Ha.Knows.at(Md.Has.host(I.Env.most(ev)), waits, v, _); kn))
