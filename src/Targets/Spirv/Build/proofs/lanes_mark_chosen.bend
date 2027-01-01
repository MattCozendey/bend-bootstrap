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
import ../../Shader/proofs/lane.bend as L
import ../../Machine/group.bend as G
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/bulk_touched.bend as Bt
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_bulk_touches.bend as Tt
import ../../Machine/proofs/together.bend as T0
import ../../Shader/proofs/shader.bend as S0
import ../../../../Shared/proofs/u32_group.bend as Gu
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_may.bend as Mm0
import ./lanes_mark_step.bend as Ms
import ./lanes_mark_turn.bend as Tu
import ./lanes_scan_state.bend as Sst

# A chosen turn of a marked call
# ==============================
#
# LEMMA step: when the model chooses a turn with the cells at the mark of Rt.scan or Rt.slide, the lane makes one turn of ./lanes_mark_turn.bend, and the rule allows it.

def AppO(+z: T.Kept, +o: Lv.Other, +two: Nat) -> Ms.Vs():
  List.append(&2, U32, Lv.Vars(z, o), Mk.Owns(two))

def fits(+left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +tw: U32, +acc: U32, +m: Mm.Buffers, o: Lv.Other, +two: Nat) -> La.Fits(AppO(T.Kept{1, left, pc, fp, alt, sp, tw, acc, m}, o, two)):
  match o:
    case Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}:
      (S0.Zeros(60n), {==})

def has(+left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +tw: U32, +acc: U32, +m: Mm.Buffers, o: Lv.Other, +two: Nat, +g: Nat, +e: {fp == Tt.Frame(g) : U32}) -> Tt.Has(AppO(T.Kept{1, left, pc, fp, alt, sp, tw, acc, m}, o, two), pc, g, two):
  match o:
    case Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}:
      ({==}, (Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, fp, Tt.Frame(g), e), ({==}, ({==}, {==}))))

def code.of(+m: Mm.Buffers, +pc: U32, +k: U32, h: Mt.Marked(m, pc, k)) -> Tt.Code(m, pc, k):
  ((a, b), (c, _)) = h
  (a, (b, c))

# the frame, and what the two functions say of it
def frame(+x: Nat, +l: Li.Le(8n, x)) -> {U32.from_nat(x) == Tt.Frame(Nat.sub(x, 8n)) : U32}:
  %Equal.sym(Nat, Nat.add(8n, Nat.sub(x, 8n)), x, K.le.sub(8n, x, l)) : {U32.from_nat(x) == Gu.U(_) : U32}
  Nm.u32.from(x)

# g: the place of the frame behind the registers
def room(+x: Nat, +g: Nat, +y: Nat, +e: {Nat.add(8n, g) == x : Nat}, +l: Li.Le(Nat.add(x, 4n), y)) -> Li.Le(Nat.add(Nat.add(g, g), 8n), Nat.sub(Nat.double(y), 16n)):
  +y2 = Nat.double(y)
  +l2 = Li.le([g, y], [Li.Two{Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.k{4n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.k{4n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.k{8n}}}, Li.E.d{Li.E.v{1n}}, ((%Equal.sym(Nat, Nat.add(8n, g), x, e) : Li.Le(Nat.add(_, 4n), y); l), ((%Equal.sym(Nat, Nat.add(8n, g), x, e) : Li.Le(Nat.add(_, 4n), y); l), Unit{})), {==})
  +m = Nat.add(Nat.add(g, g), 8n)
  Li.le([m, Nat.sub(y2, 16n)], [Li.Two{Li.E.a{Li.E.k{16n}, Li.E.v{0n}}, Li.E.a{Li.E.k{16n}, Li.E.v{1n}}}], Li.E.v{0n}, Li.E.v{1n}, ((%Equal.sym(Nat, Nat.add(16n, Nat.sub(y2, 16n)), y2, K.le.sub(16n, y2, K.le.trans(16n, Nat.add(16n, m), y2, K.le.add(16n, m), l2))) : Li.Le(Nat.add(16n, m), _); l2), Unit{}), {==})

def below(+top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +t4: Li.Le(4n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16())) -> Li.Le(Nat.add(Fr.Fp(Fr.Depth(cs), top, bank), 4n), Fr.Frame.end(top)):
  +x = Fr.Fp(Fr.Depth(cs), top, bank)
  Li.le([x, top, Nat.mul(1n+Fr.Depth(cs), Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{2n}}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.k{4n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{4n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}},
    (Fr.fp.end(Fr.Depth(cs), top, bank), (Fr.mul.le.l(1n+Fr.Depth(cs), Nms.n16(), Nat.double(top), deep), (t4, Unit{}))), {==})

def links(+top: Nat) -> {Nat.double(Fr.Frame.end(top)) == Sl.Slice.links(Nat.double(top)) : Nat}:
  Sst.links(top)

def fits.links(+top: Nat, +v: Mm.Buffers, h: Bsc.Held(top, v)) -> Pc.Fits(Nat.add(Sl.Slice.links(Nat.double(top)), 100n)):
  (+z, (_, (+f, +l))) = h
  Nm.fits.more(Nms.n30(), 2n, Nat.add(Sl.Slice.links(Nat.double(top)), 100n), Nm.fits.le(Nms.n30(), Nat.add(Sl.Slice.links(Nat.double(top)), 100n), z, l, f))

def fair(b: Bool) -> Bt.Fair(Bg.Bulk.number(Wa.Fun(b)), Mm0.Zones()):
  match b:
    case True{}:
      Mm0.fair.scan()
    case False{}:
      Mm0.fair.slide()

# what the rule asks of the places that the turn touches
def touches(+b: Bool, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +pc: U32, +acc: U32, +left: U32, +v: Mm.Buffers, +o: Lv.Other, +t4: Li.Le(4n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +ho: Bsc.Held(top, v), +et: {U32.to_nat(U32.from_nat(Nat.double(top))) == Nat.double(top) : Nat}, +mk: Mt.Marked(v, pc, Bg.Bulk.number(Wa.Fun(b)))) ->
  {Mk.Touches.may(Mk.Turn.touches(Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o), v)) == True{} : Bool}:
  +d = Bf.Cpu(pc, top, cs, bank, acc)
  +x = Fr.Fp(Fr.Depth(cs), top, bank)
  +g = Nat.sub(Fr.Fp(Fr.Depth(cs), top, bank), 8n)
  +l8 = {K.le.trans(8n, 64n, x, {==}, Fr.fp.ge64(Fr.Depth(cs), top, bank)) : Li.Le(8n, x)}
  +eg = {K.le.sub(8n, x, l8) : {Nat.add(8n, g) == x : Nat}}
  +fp = U32.from_nat(x)
  +alt = U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank))
  +sp = U32.from_nat(Fr.Depth(cs))
  %Equal.sym(Nat, Mk.Two(Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o)), Nat.double(top), Equal.trans(Nat, Mk.Two(Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o)), U32.to_nat(U32.from_nat(Nat.double(top))), Nat.double(top), Ms.two.of(d, left, U32.from_nat(Nat.double(top)), v, o), et)) : {Mk.Touches.may(T0.Code.touches(G.Group.turn(), 0, 0, 0, List.append(&2, U32, Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o), Mk.Owns(_)), v)) == True{} : Bool}
  Mm0.touches(AppO(T.Kept{1, left, pc, fp, alt, sp, U32.from_nat(Nat.double(top)), acc, v}, o, Nat.double(top)), v, pc, g, Nat.double(top), Bg.Bulk.number(Wa.Fun(b)), fits(left, pc, fp, alt, sp, U32.from_nat(Nat.double(top)), acc, v, o, Nat.double(top)), has(left, pc, fp, alt, sp, U32.from_nat(Nat.double(top)), acc, v, o, Nat.double(top), g, frame(x, l8)), code.of(v, pc, Bg.Bulk.number(Wa.Fun(b)), mk),
    (%links(top) : Li.Le(Nat.add(Nat.add(g, g), 8n), Nat.sub(_, 16n)); room(x, g, Fr.Frame.end(top), eg, below(top, cs, bank, t4, deep))), (Li.le([g], [Li.Two{Li.E.k{64n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}}], Li.E.k{56n}, Li.E.v{0n}, ((%Equal.sym(Nat, Nat.add(8n, g), x, eg) : Li.Le(64n, _); Fr.fp.ge64(Fr.Depth(cs), top, bank)), Unit{}), {==}), fits.links(top, v, ho)), fair(b))

# the lane after it
def Chosen(+q: Qr.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +c: Md.Cfg, +v: Mm.Buffers, +left: U32, +bb: Nat, +r: Md.Rest) -> Data:
  Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.And(Ms.Up(Qr.Step(q, c, most), u, left, d1, U32.from_nat(Nat.double(top)), bb, Mk.Taken(r)), Gc.And(Tu.After(Qr.Rule.zo(q), b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d1, u), Tu.Stays(Qr.Rule.zo(q), v, u)))))

def step.on(+q: Qr.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +c: Md.Cfg, +v: Mm.Buffers, +left: U32, +bb: Nat, +r: Md.Rest, +t4: Li.Le(4n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +ho: Bsc.Held(top, v), +et: {U32.to_nat(U32.from_nat(Nat.double(top))) == Nat.double(top) : Nat}, +mk: Mt.Marked(v, pc, Bg.Bulk.number(Wa.Fun(b))), +z: S.Control.is(v, 0, 0), +ch: {Mk.Cfg.mark(c) == True{} : Bool}, +o: Lv.Other, +ec: {c == Md.Cfg.on{Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o), v, bb, r} : Md.Cfg}, +lb: L.Le(1n+U32.to_nat(left), bb), +ws: Ms.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +ys: Ms.Vs(), +to: S.Vars.cpu(ws, d1), +run: Sc.Runs(Gt.Lane.vars(Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o), Sc.Owns(Nat.double(top))), v, Gt.Lane.vars(ws, ys), u), h: Gc.And(Tu.After(Qr.Rule.zo(q), b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, d1, u), Tu.Stays(Qr.Rule.zo(q), v, u))) -> Chosen(q, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, c, v, left, bb, r):
  (+af, +sy) = h
  (d1, (u, (Ms.step(q, c, v, left, Bf.Cpu(pc, top, cs, bank, acc), Nat.double(top), U32.from_nat(Nat.double(top)), bb, r, most, d1, ws, ys, u, et, ch, z, o, ec, lb, run, to, (K.p2.fst({Mk.Mem.kept(Qr.Rule.zo(q), v, u) == True{} : Bool}, Gc.And(Gc.And({Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>}, Gc.And({Me.Read(u, 0, 1) == Me.Read(v, 0, 1) : Maybe<&2, U32>}, {Me.Read(u, 0, 5) == Me.Read(v, 0, 5) : Maybe<&2, U32>})), Gc.And({Mm.Buffers.at(u, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>})), sy), touches(b, top, cs, bank, pc, acc, left, v, o, t4, deep, ho, et, mk))), (af, sy))))

def step.in(+q: Qr.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +c: Md.Cfg, +v: Mm.Buffers, +left: U32, +bb: Nat, +r: Md.Rest, +t4: Li.Le(4n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +ho: Bsc.Held(top, v), +et: {U32.to_nat(U32.from_nat(Nat.double(top))) == Nat.double(top) : Nat}, +mk: Mt.Marked(v, pc, Bg.Bulk.number(Wa.Fun(b))), +z: S.Control.is(v, 0, 0), +ch: {Mk.Cfg.mark(c) == True{} : Bool}, +o: Lv.Other, +ec: {c == Md.Cfg.on{Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o), v, bb, r} : Md.Cfg}, +lb: L.Le(1n+U32.to_nat(left), bb), +way: Wa.Way(Qr.Rule.zo(q), b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, v), h: Sc.Went(Nat.double(top), Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o), v)) -> Chosen(q, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, c, v, left, bb, r):
  (+ws, (+u, (+bk, ((+d1, +to), (+ys, +run))))) = h
  step.on(q, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, c, v, left, bb, r, t4, deep, ho, et, mk, z, ch, o, ec, lb, ws, u, d1, ys, to, run, Tu.turn(Qr.Rule.zo(q), b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, v, Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o), ws, u, d1, Ms.full(left, Bf.Cpu(pc, top, cs, bank, acc), U32.from_nat(Nat.double(top)), v, o), bk, to, way))

# LEMMA
def step(+q: Qr.Rule, +b: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +pg: Nat, +max: Nat, +e: Bm.Entry, +k: Nat, +y: Nat, +c: Md.Cfg, +v: Mm.Buffers, +left: U32, +bb: Nat, +r: Md.Rest, +t4: Li.Le(4n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +ho: Bsc.Held(top, v), +et: {U32.to_nat(U32.from_nat(Nat.double(top))) == Nat.double(top) : Nat}, +mk: Mt.Marked(v, pc, Bg.Bulk.number(Wa.Fun(b))), +z: S.Control.is(v, 0, 0), +ch: {Mk.Cfg.mark(c) == True{} : Bool}, +way: Wa.Way(Qr.Rule.zo(q), b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, v), up: Aw.Up(c, v, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), acc, bb, r)) -> Chosen(q, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, c, v, left, bb, r):
  ((+o, +ec), +lb) = up
  step.in(q, b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, c, v, left, bb, r, t4, deep, ho, et, mk, z, ch, o, ec, lb, way, Tu.goes(Qr.Rule.zo(q), b, n, top, cs, bank, most, pc, acc, pg, max, e, k, y, v, Lv.Vars(Ms.Kept(Bf.Cpu(pc, top, cs, bank, acc), left, U32.from_nat(Nat.double(top)), v), o), Ms.full(left, Bf.Cpu(pc, top, cs, bank, acc), U32.from_nat(Nat.double(top)), v, o), way))
