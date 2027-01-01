# The turns that ask the host
# ===========================
#
# A question of the start is a turn that writes the words 3, 4 and 0 of control. LAW short: the end without memory. LEMMA hosted: any question
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/step.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Ln
import ./lanes_boot_keep.bend as Ke
import ./lanes_boot_laws.bend as Bw
import ./lanes_boot_puts.bend as Pu
import ./lanes_boot_steps.bend as Bs
import ./lanes_boot_turn.bend as Tu
import ./lanes_boots.bend as B
import ./lanes_solo.bend as So
import ./lanes_state.bend as S
import ./lanes_x2.bend as X

def Ws(+st: U32, +x: U32, +y: U32) -> List<&2, Lo.Low>:
  [Lo.Low{3, x}, Lo.Low{4, y}, Lo.Low{0, st}]

def Js() -> List<&2, U32>:
  [3, 4, 0]

def Hosted(+n: Nat, +vs: B.Vars(), +i: U32, +st: U32, +x: U32, +y: U32, +z: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, w => Gc.And(Tu.Ran(n, vs, i, u, z, w, st), Gc.And(Gc.And(Pu.Puts(Js(), u, w), Lo.Lows(Ws(st, x, y), u, w)), Gc.And(S.Control.is(w, 0, st), Gc.And(S.Control.is(w, 3, x), S.Control.is(w, 4, y))))))

# LEMMA
def hosted(+n: Nat, +vs: B.Vars(), +i: U32, +st: U32, +x: U32, +x2: U32, +y: U32, +y2: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +bi: Lo.Big(u), ins: St.Ins(Gr.U(n), u, pc, fp, 70, 0, st, x, x2, y, y2), rn: B.Runs(vs, n, S.Cpu{pc, fp, alt, sp, acc}, i)) ->
  Hosted(n, vs, i, st, x, y, S.Cpu{U32.add(pc, 4), fp, alt, sp, acc}, u):
  +two = Gr.U(n)
  +m2 = Sv.Spirv.with_control(u, 3, x)
  +h1 = {Lo.wrote(u, 3, x, bi, {==}) : {Me.Write(u, 0, 3, x) == Some{m2} : Maybe<&2, Mm.Buffers>}}
  +b2 = {Lo.big.move(u, m2, bi, W.size(u, 0, 3, x, m2, 0, h1)) : Lo.Big(m2)}
  +m3 = Sv.Spirv.with_control(m2, 4, y)
  +h2 = {Lo.wrote(m2, 4, y, b2, {==}) : {Me.Write(m2, 0, 4, y) == Some{m3} : Maybe<&2, Mm.Buffers>}}
  +b3 = {Lo.big.move(m2, m3, b2, W.size(m2, 0, 4, y, m3, 0, h2)) : Lo.Big(m3)}
  +w = Sv.Spirv.with_control(m3, 0, st)
  +h3 = {Lo.wrote(m3, 0, st, b3, {==}) : {Me.Write(m3, 0, 0, st) == Some{w} : Maybe<&2, Mm.Buffers>}}
  (w, (Tu.turn(n, vs, i, st, pc, fp, alt, sp, acc, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, w,
      Tu.plain(two, pc, fp, alt, sp, acc, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, w, D.none(70, two, pc, fp, alt, sp, acc, 0, st, x, x2, y, y2, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, st, x, x2, fp, w, ins, Ch.host(two, pc, fp, alt, sp, acc, 0, st, x, x2, y, y2, u, m2, m3, w, h1, h2, h3), ({==}, {==}))), Unit{}, rn),
    (((x, (m2, ({==}, (h1, (y, (m3, ({==}, (h2, (st, (w, ({==}, (h3, {==})))))))))))), (m2, ({==}, (h1, (m3, ({==}, (h2, (w, ({==}, (h3, {==})))))))))),
      (W.there(m3, 0, 0, st, w, h3), (Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 3), Me.Read(m3, 0, 3), Some{x}, W.other(m3, 0, 0, st, w, 0, 3, h3, {==}), Equal.trans(Maybe<&2, U32>, Me.Read(m3, 0, 3), Me.Read(m2, 0, 3), Some{x}, W.other(m2, 0, 4, y, m3, 0, 3, h2, {==}), W.there(u, 0, 3, x, m2, h1))),
        Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 4), Me.Read(m3, 0, 4), Some{y}, W.other(m3, 0, 0, st, w, 0, 4, h3, {==}), W.there(m2, 0, 4, y, m3, h2)))))))

# What a question leaves
# ----------------------

def count(+js: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +p: Pu.Puts(js, u, w), +a: S.Yes(Pu.Away(js, G.Reg.start())), +b: S.Yes(Pu.Away(js, G.Reg.base())), h: So.Early.count(u)) -> So.Early.count(w):
  match h:
    case Inl{z}:
      Inl{Ke.says(js, u, w, G.Reg.base(), 0, b, p, z)}
    case Inr{Inl{z}}:
      Inr{Inl{Ke.says(js, u, w, G.Reg.start(), 0, a, p, z)}}
    case Inr{Inr{Tuple{z, Tuple{m, Tuple{+x, q}}}}}:
      Inr{Inr{(Ke.says(js, u, w, G.Reg.base(), G.Start.bytes(), b, p, z), ((%Ke.read.of(u, w, 1, 128, Pu.beside(js, u, w, 1, {==}, p)) : {_ == Some{0} : Maybe<&2, U32>}; m), (x, (%Ke.read.of(u, w, 2, 0, Pu.beside(js, u, w, 2, {==}, p)) : {_ == Some{x} : Maybe<&2, U32>}; q))))}}

def five(+js: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +p: Pu.Puts(js, u, w), +a: S.Yes(Pu.Away(js, 5))) -> So.Five(u, w):
  Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 5), Me.Read(w, 0, 5), Pu.word(js, u, w, 5, p, a))

def behind(+js: List<&2, U32>, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +p: Pu.Puts(js, u, w), h: Lo.Big(u)) -> So.Behind.same(two, u, w):
  (+n, (+e, _)) = h
  Pu.behind(js, u, w, two, n, e, p)

def common.big(+z: X.Fixed, +q: U32, +u: Mm.Buffers, h: Bs.Common(z, q, u)) -> Lo.Big(u):
  (_, (_, ((_, (_, b)), _))) = h
  b

def common.count(+z: X.Fixed, +q: U32, +u: Mm.Buffers, h: Bs.Common(z, q, u)) -> So.Early.count(u):
  (_, (_, (_, c))) = h
  c

# LEMMA: a turn that writes the words js of control comes to the place p
def turned(+z: X.Fixed, +q: U32, +pl: Bs.Place, +js: List<&2, U32>, +vs: B.Vars(), +i: U32, +u: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +fine: X.Fixed.fine(z), +co: Bs.Common(z, q, u), +p: Pu.Puts(js, u, w), +a1: S.Yes(Pu.Away(js, 1)), +a5: S.Yes(Pu.Away(js, 5)), +st: S.Control.is(w, 0, Bs.Place.status(pl)), +cw: So.Early.count(w), +pd: S.Placed(y), sp: Bs.Spot(z, pl, y, w),
  r: Tu.Ran(Bs.Two(z), vs, i, u, y, w, Bs.Place.status(pl))) -> Bw.Turned(z, pl, vs, i, u):
  (+ws, rr) = r
  (ws, (y, (w, (rr, ((behind(js, Bs.Two(z), u, w, p, common.big(z, q, u, co)), five(js, u, w, p, a5)), ((Ke.common(z, q, Bs.Place.status(pl), js, u, w, fine, p, a1, a5, st, cw, co), pd), sp))))))

# The end without memory
# ----------------------

# what the instruction has for the words 3 and 4
def Filler() -> U32:
  De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0)

def short.to(+z: X.Fixed, +vs: B.Vars(), +i: U32, +x: U32, +y: U32, +c: S.Cpu, +u: Mm.Buffers, +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +nw: Bs.Narrow(u), +no: {Bs.Free(z) == False{} : Bool}, +pd: S.Placed(c), h: Hosted(Bs.Two(z), vs, i, 5, x, y, c, u)) -> Bw.Turned(z, Bs.Out{}, vs, i, u):
  (+w, (r, ((+p, _), (+st, _)))) = h
  turned(z, 0, Bs.Out{}, Js(), vs, i, u, c, w, fine, co, p, {==}, {==}, st, count(Js(), u, w, p, {==}, {==}, common.count(z, 0, u, co)), pd, (Ke.says(Js(), u, w, G.Wait.wide(), 0, {==}, p, nw), no), r)

def short.at(+z: X.Fixed, +vs: B.Vars(), +i: U32, +zc: S.Cpu, +pc: U32, +kc: U32, +alt: U32, +u: Mm.Buffers, +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +nw: Bs.Narrow(u), +no: {Bs.Free(z) == False{} : Bool}, +e: {zc == S.Cpu{pc, 64, alt, 0, 4294967295} : S.Cpu}, +bl: Bl.Block([Bt.Stop5Instr()], Bs.Nums(z), u, pc, kc), rn: B.Runs(vs, Bs.Two(z), zc, i)) -> Bw.Turned(z, Bs.Out{}, vs, i, u):
  +two = Bs.Two(z)
  short.to(z, vs, i, Filler(), Filler(), S.Cpu{U32.add(pc, 4), 64, alt, 0, 4294967295}, u, fine, co, nw, no, {==},
    hosted(two, vs, i, 5, Filler(), 0, Filler(), 0, pc, 64, alt, 0, 4294967295, u, common.big(z, 0, u, co), Bt.stop5.ins(Gr.U(two), Bs.Nums(z), u, pc, kc, 64, bl), (%e : B.Runs(vs, two, _, i); rn)))

def short.of(+z: X.Fixed, +fine: X.Fixed.fine(z), +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), h: Bs.Here(z, Bs.Short{}, zc, u), rn: B.Runs(vs, Bs.Two(z), zc, i)) -> Bw.Turned(z, Bs.Out{}, vs, i, u):
  ((co, _), ((+pc, (+kc, (e, bl))), (nw, no))) = h
  short.at(z, vs, i, zc, pc, kc, U32.from_nat(Fr.Alt(0n, Bs.Top(z), False{})), u, fine, co, nw, no, e, bl, rn)

# LAW
def short() -> Bw.Short.law():
  +z => +fine => +zc => +u => h => +i => +vs => rn => short.of(z, fine, zc, u, i, vs, h, rn)
