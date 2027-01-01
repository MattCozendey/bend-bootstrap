import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/round_kit.bend as Rk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/lane_start.bend as Lst
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/state.bend as Ls
import ../group.bend as Bg
import ./lanes_scans.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bulk_fn.bend as Bf
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_bulk_left.bend as Lf
import ./lanes_scan_left.bend as Scl
import ./lanes_slide_left.bend as Sld
import ./lanes_mark_rounds.bend as Mr
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_may.bend as Mm0
import ./lanes_slide_law.bend as Sll
import ../../Link/proofs/state.bend as Ls0
import ../../Machine/group.bend as G
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/code_kept.bend as Ckd

# One turn of a marked call
# =========================
#
# LEMMA turn: the lane is still between two turns with less to do, or it is behind the mark with the words and the state of the entry e. And what the rule asks of such a turn (Mem.kept) holds, and the words that the host looks at stay.

# the state of the entry e
def End(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pg: Nat, +max: Nat, e: Bm.Entry, +u: Mm.Buffers) -> Data:
  match e:
    case Bm.Entry{+us, Nt.State{+m, +gs, _, _, _}}:
      Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, u, most)

def After(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +d: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({d == Bf.Cpu(pc, top, cs, bank, acc) : S.Cpu}, Hp.Ex(Nat, k2 => Hp.Ex(Nat, y2 => Gc.And(Bf.Less(k, y, k2, y2), Wa.Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k2, y2, u))))),
    Gc.And({d == Bf.Cpu(U32.add(pc, 4), top, cs, bank, acc) : S.Cpu}, Gc.And(N.Scan.none(u, Nat.double(top)), End(n, top, cs, bank, most, pg, max, e, u))))

# what a turn does not change
def Stays(+nr: Ck.Rule, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And({Mk.Mem.kept(nr, v, u) == True{} : Bool}, Gc.And(Gc.And({Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>}, Gc.And({Me.Read(u, 0, 1) == Me.Read(v, 0, 1) : Maybe<&2, U32>}, {Me.Read(u, 0, 5) == Me.Read(v, 0, 5) : Maybe<&2, U32>})), Gc.And({Mm.Buffers.at(u, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>})))

# a word before the frames, which is not the one that a scan writes
def off(+top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +len: Nat, +o: U32, +l: Li.Le(1n+U32.to_nat(o), 128n), +ne: {U32.is_eq(o, 24) == False{} : Bool}) -> Bf.Off.control(Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), len, o):
  (Inl{K.le.trans(1n+U32.to_nat(o), 128n, Nat.double(Fr.Fp(Fr.Depth(cs), top, bank)), l, K.double.le(64n, Fr.Fp(Fr.Depth(cs), top, bank), Fr.fp.ge64(Fr.Depth(cs), top, bank)))}, (ne,
    Inl{K.le.trans(1n+U32.to_nat(o), 128n, Nat.add(Sl.Slice.links(Nat.double(top)), 96n), l, K.le.trans(128n, Sl.Slice.links(Nat.double(top)), Nat.add(Sl.Slice.links(Nat.double(top)), 96n), K.le.add(128n, Nat.mul(32n, Nat.double(top))), K.le.add(Sl.Slice.links(Nat.double(top)), 96n)))}))

def p.one(-A: Type, -B: Type, -C: Data, -D: Data, h: A & B & Gc.And(C, D)) -> A:
  (x, _) = h
  x

def p.two(-A: Type, -B: Type, -C: Data, -D: Data, h: A & B & Gc.And(C, D)) -> B:
  (_, (x, _)) = h
  x

def p.size(-A: Type, -B: Type, -C: Data, -D: Data, h: A & B & Gc.And(C, D)) -> C:
  (_, (_, (x, _))) = h
  x

def code.of(+two: Nat, +vs: Sc.Vs(), +v: Mm.Buffers, +ws: Sc.Vs(), +u: Mm.Buffers, h: N.Bulk(two, vs, v, ws, u)) -> {Mm.Buffers.at(u, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}:
  (+xs, (+ys, (_, (_, (_, +e))))) = h
  Ckd.code(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, xs), v, 3, Me.St{List.append(&2, U32, ws, ys), u}, {==}, e)

def got.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +a: Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, y, v)) -> Bf.After(k1 => y1 => v1 => Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), k, y, d, u) & Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{11n}, [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 1n, v, u) & Bf.Sizes(v, u):
  Scl.turn.at(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg), p, m, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a)

def after.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +a: Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, y, v)) -> Bf.After(k1 => y1 => v1 => Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), k, y, d, u):
  p.one(Bf.After(k1 => y1 => v1 => Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), k, y, d, u), Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{11n}, [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 1n, v, u), {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, got.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a))

def keeps.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +a: Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, y, v)) -> Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{11n}, [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 1n, v, u):
  p.two(Bf.After(k1 => y1 => v1 => Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), k, y, d, u), Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{11n}, [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 1n, v, u), {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, got.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a))

def size.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +a: Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, y, v)) -> {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}:
  p.size(Bf.After(k1 => y1 => v1 => Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), k, y, d, u), Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{11n}, [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 1n, v, u), {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, got.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a))

def word.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +a: Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, y, v), +o: U32, +l: Li.Le(1n+U32.to_nat(o), 128n), +ne: {U32.is_eq(o, 24) == False{} : Bool}) -> {Me.Read(u, 0, o) == Me.Read(v, 0, o) : Maybe<&2, U32>}:
  keeps.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a)(0)(o)(off(top, cs, bank, 1n, o, l, ne))

def stays.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +a: Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, y, v), +my: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max)) -> Stays(nr, v, u):
  (Mm0.kept(Bm.Fn.writes(Nt.Fn.rt{11n}, [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 1n, v, u, nr, my, keeps.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a)), ((word.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 0, {==}, {==}), (word.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 1, {==}, {==}), word.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 5, {==}, {==}))),
    (code.of(Nat.double(top), vs, v, ws, u, bk), size.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a))))

def pg.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +a: Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, y, v), h: Wa.Pg(n, pg, v)) -> Wa.Pg(n, pg, u):
  (+w1, +w2) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 32), Me.Read(v, 0, 32), Some{Ls0.Shown(Lr.Nums.has_host(n), pg)}, word.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 32, {==}, {==}), w1), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 33), Me.Read(v, 0, 33), Some{0}, word.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 33, {==}, {==}), w2))

# the lane goes on, or it is at the end
def on.scan.at(p: Ps.Pass, +nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +u: Mm.Buffers, +d: S.Cpu, +my: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max), +one: Li.Le(1n, pg), +pv: Wa.Pg(n, pg, u), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), kp: Scl.Kept(m, gs, pg, max, x, Lf.Tp(gs), Scl.Te(m, gs, x, pg), p, K, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max))), h: Bf.After(k1 => y1 => v1 => Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), k, y, d, u)) -> After(nr, True{}, n, top, cs, bank, most, pc, acc, pg, max, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), k, y, d, u):
  match p kp h:
    case Ps.Pass{+ws2, +t2, +x2, +l2} +kp1 Inl{Tuple{+ed, Tuple{+k2, Tuple{+y2, Tuple{+l, +a}}}}}:
      Inl{(ed, (k2, (y2, (l, (m, (gs, (Wa.Scan{x, Ps.Pass{ws2, t2, x2, l2}}, (K, ((Unit{}, my), ((fc, (kp1, a)), (one, pv)))))))))))}
    case Ps.Pass{+ws2, +t2, +x2, +l2} +kp1 Inr{Tuple{+ed, Tuple{_, Tuple{+no, Tuple{+pg2, Tuple{+le, +st}}}}}}:
      Inr{(ed, (no, Wa.pg.down(n, top, cs, bank, most, ws2, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{t2}), pg, pg2, max, [Nt.Wd.adr{x2}], u, le, one, pv, st)))}

def on.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +u: Mm.Buffers, +d: S.Cpu, +my: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max), +one: Li.Le(1n, pg), +pv: Wa.Pg(n, pg, u), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +kp: Scl.Kept(m, gs, pg, max, x, Lf.Tp(gs), Scl.Te(m, gs, x, pg), p, K, e), +ee: {e == Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)) : Bm.Entry}, h: Bf.After(k1 => y1 => v1 => Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), k, y, d, u)) -> After(nr, True{}, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d, u):
  +kp2 = {(%ee : Scl.Kept(m, gs, pg, max, x, Lf.Tp(gs), Scl.Te(m, gs, x, pg), p, K, _); kp) : Scl.Kept(m, gs, pg, max, x, Lf.Tp(gs), Scl.Te(m, gs, x, pg), p, K, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)))}
  %Equal.sym(Bm.Entry, e, Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)), ee) : After(nr, True{}, n, top, cs, bank, most, pc, acc, pg, max, _, k, y, d, u)
  on.scan.at(p, nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, K, pe, k, y, u, d, my, one, pv, fc, kp2, h)

def got.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v)) -> Bf.After(k1 => y1 => v1 => Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), k, y, d, u) & Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{12n}, Sld.Two(i, j), Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 2n, v, u) & Bf.Sizes(v, u):
  Sld.turn(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, pe, K, k, y, v, vs, ws, u, d, fr, bk, to, fc, a)

def after.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v)) -> Bf.After(k1 => y1 => v1 => Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), k, y, d, u):
  p.one(Bf.After(k1 => y1 => v1 => Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), k, y, d, u), Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{12n}, Sld.Two(i, j), Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 2n, v, u), {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, got.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a))

def keeps.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v)) -> Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{12n}, Sld.Two(i, j), Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 2n, v, u):
  p.two(Bf.After(k1 => y1 => v1 => Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), k, y, d, u), Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{12n}, Sld.Two(i, j), Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 2n, v, u), {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, got.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a))

def size.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v)) -> {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}:
  p.size(Bf.After(k1 => y1 => v1 => Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), k, y, d, u), Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{12n}, Sld.Two(i, j), Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 2n, v, u), {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, got.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a))

def word.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v), +o: U32, +l: Li.Le(1n+U32.to_nat(o), 128n), +ne: {U32.is_eq(o, 24) == False{} : Bool}) -> {Me.Read(u, 0, o) == Me.Read(v, 0, o) : Maybe<&2, U32>}:
  keeps.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a)(0)(o)(off(top, cs, bank, 2n, o, l, ne))

def stays.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v), +my: Mr.May(nr, 12n, Sld.Two(i, j), m, gs, pg, max)) -> Stays(nr, v, u):
  (Mm0.kept(Bm.Fn.writes(Nt.Fn.rt{12n}, Sld.Two(i, j), Mr.St(m, gs, pg, max, Nil{})), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), 2n, v, u, nr, my, keeps.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a)), ((word.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 0, {==}, {==}), (word.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 1, {==}, {==}), word.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 5, {==}, {==}))),
    (code.of(Nat.double(top), vs, v, ws, u, bk), size.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a))))

def pg.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v), h: Wa.Pg(n, pg, v)) -> Wa.Pg(n, pg, u):
  (+w1, +w2) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 32), Me.Read(v, 0, 32), Some{Ls0.Shown(Lr.Nums.has_host(n), pg)}, word.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 32, {==}, {==}), w1), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 33), Me.Read(v, 0, 33), Some{0}, word.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, 33, {==}, {==}), w2))


def on.slide.at(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +u: Mm.Buffers, +d: S.Cpu, +my: Mr.May(nr, 12n, Sld.Two(i, j), m, gs, pg, max), +one: Li.Le(1n, pg), +pv: Wa.Pg(n, pg, u), +hp: Sll.Heap(gs, m, i, j, pg), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), h: Bf.After(k1 => y1 => v1 => Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), k, y, d, u)) -> After(nr, False{}, n, top, cs, bank, most, pc, acc, pg, max, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), k, y, d, u):
  match h:
    case Inl{Tuple{+ed, Tuple{+k2, Tuple{+y2, Tuple{+l, +a}}}}}:
      Inl{(ed, (k2, (y2, (l, (m, (gs, (Wa.Slide{i, j}, (K, ((Unit{}, my), ((hp, (fc, ((pe, {==}), a))), (one, pv)))))))))))}
    case Inr{Tuple{+ed, Tuple{_, Tuple{+no, Tuple{+pg2, Tuple{+le, +st}}}}}}:
      Inr{(ed, (no, Wa.pg.down(n, top, cs, bank, most, Bm.Down(Sld.Long(gs, i), Nat.sub(i, j), Lf.Hi(gs), Lf.Tp(gs), m, i, j), gs, pg, pg2, max, Sld.Two(Nat.add(Sld.Long(gs, i), i), Nat.add(Sld.Long(gs, i), j)), u, le, one, pv, st)))}

def on.slide(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +K: Nat, +pe: Nat, +k: Nat, +y: Nat, +u: Mm.Buffers, +d: S.Cpu, +my: Mr.May(nr, 12n, Sld.Two(i, j), m, gs, pg, max), +one: Li.Le(1n, pg), +pv: Wa.Pg(n, pg, u), +hp: Sll.Heap(gs, m, i, j, pg), +fc: Sll.Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +ee: {e == Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j) : Bm.Entry}, h: Bf.After(k1 => y1 => v1 => Sld.Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k1, y1, v1), n, top, pc, cs, bank, acc, most, pg, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), k, y, d, u)) -> After(nr, False{}, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d, u):
  %Equal.sym(Bm.Entry, e, Sld.En(Sld.Long(gs, i), gs, m, pe, max, i, j), ee) : After(nr, False{}, n, top, cs, bank, most, pc, acc, pg, max, _, k, y, d, u)
  on.slide.at(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, pe, k, y, u, d, my, one, pv, hp, fc, h)


def entry.scan(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +t: Nat, +end: Nat, +p: Ps.Pass, +K: Nat, +e: Bm.Entry, h: Scl.Kept(m, gs, pg, max, x, t, end, p, K, e)) -> Hp.Ex(Nat, pe => {e == Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)) : Bm.Entry}):
  (_, (_, (_, a))) = h
  a

def turn.scan(+nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +p: Ps.Pass, +e: Bm.Entry, +K: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +one: Li.Le(1n, pg), +pv: Wa.Pg(n, pg, v), +my: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max), +fc: Bsc.Firm(top, cs, bank, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg)), +kp: Scl.Kept(m, gs, pg, max, x, Lf.Tp(gs), Scl.Te(m, gs, x, pg), p, K, e), +a: Scl.Mid.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, K, k, y, v), h: Hp.Ex(Nat, pe => {e == Bm.Scan.done(p, Scl.At.words(gs, m, pe, max)) : Bm.Entry})) -> Gc.And(After(nr, True{}, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d, u), Stays(nr, v, u)):
  (+pe, +ee) = h
  (on.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, u, d, my, one, pg.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, pv), fc, kp, ee, after.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a)), stays.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, my))

def goes.ep(q: Wa.Par, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +K: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), h: Wa.Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, q, K, k, y, v)) -> Sc.Went(Nat.double(top), vs, v):
  match q h:
    case Wa.Scan{+x, +p} Tuple{+fc, Tuple{_, +a}}:
      Scl.goes.at(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg), p, K, k, y, v, vs, fr, fc, a)
    case Wa.Slide{+i, +j} Tuple{_, Tuple{+fc, Tuple{_, +a}}}:
      Sld.goes(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, fc, K, k, y, v, vs, fr, a)

def small.ep(q: Wa.Par, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +K: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, h: Wa.Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, q, K, k, y, v)) -> {Nm.fits(Nms.n29(), y) == True{} : Bool}:
  match q h:
    case Wa.Scan{+x, +p} Tuple{_, Tuple{_, +a}}:
      K.p2.snd(Li.Le(k, K), {Nm.fits(Nms.n29(), y) == True{} : Bool}, Scl.small(n, top, cs, bank, most, pc, acc, gs, pg, max, Lf.Lo(gs), Lf.Hi(gs), x, Scl.Te(m, gs, x, pg), p, K, k, y, v, a))
    case Wa.Slide{+i, +j} Tuple{_, Tuple{_, Tuple{_, +a}}}:
      K.p2.snd(Li.Le(k, K), {Nm.fits(Nms.n29(), y) == True{} : Bool}, Sld.small(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, K, k, y, v, a))

def turn.of(b: Bool, q: Wa.Par, +nr: Ck.Rule, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +K: Nat, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), +one: Li.Le(1n, pg), +pv: Wa.Pg(n, pg, v), iq: Wa.Par.is(b, q), my: Wa.May(nr, b, Wa.Par.us(q), m, gs, pg, max), h: Wa.Ep(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, q, K, k, y, v)) -> Gc.And(After(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d, u), Stays(nr, v, u)):
  match b q iq my h:
    case True{} Wa.Scan{+x, +p} _ +my1 Tuple{+fc, Tuple{+kp, +a}}:
      turn.scan(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, p, e, K, k, y, v, vs, ws, u, d, fr, bk, to, one, pv, my1, fc, kp, a, entry.scan(m, gs, pg, max, x, Lf.Tp(gs), Scl.Te(m, gs, x, pg), p, K, e, kp))
    case False{} Wa.Slide{+i, +j} _ +my1 Tuple{+hp, Tuple{+fc, Tuple{Tuple{+pe, +ee}, +a}}}:
      (on.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, u, d, my1, one, pg.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, pv), hp, fc, ee, after.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a)), stays.slide(nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, K, pe, k, y, v, vs, ws, u, d, fr, bk, to, fc, a, my1))
    case True{} Wa.Slide{_, _} x _ _:
      Empty.absurd(Gc.And(After(nr, True{}, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d, u), Stays(nr, v, u)), x)
    case False{} Wa.Scan{_, _} x _ _:
      Empty.absurd(Gc.And(After(nr, False{}, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d, u), Stays(nr, v, u)), x)

# LEMMA
def turn(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +bk: N.Bulk(Nat.double(top), vs, v, ws, u), +to: S.Vars.cpu(ws, d), h: Wa.Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, v)) -> Gc.And(After(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d, u), Stays(nr, v, u)):
  (+m, (+gs, (+q, (+K, ((iq, my), (ep, (+one, +pv))))))) = h
  turn.of(b, q, nr, n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, K, k, y, v, vs, ws, u, d, fr, bk, to, one, pv, iq, my, ep)

# there is one
def goes(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), h: Wa.Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, v)) -> Sc.Went(Nat.double(top), vs, v):
  (+m, (+gs, (+q, (+K, (_, (ep, _)))))) = h
  goes.ep(q, n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, K, k, y, v, vs, fr, ep)

# the two numbers of what is left are small
def small(+nr: Ck.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +v: Mm.Buffers, h: Wa.Way(nr, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, v)) -> {Nm.fits(Nms.n29(), y) == True{} : Bool}:
  (+m, (+gs, (+q, (+K, (_, (ep, _)))))) = h
  small.ep(q, n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, K, k, y, v, ep)
