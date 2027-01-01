# The registers of a lane that starts a dispatch
# ==============================================
#
# Machine.resume changes nothing (Fresh of ./lanes_lane.bend), so the variables are what the words 6 to 10 of the slice say. The lane has begun its work, so its frame is not 0 (Cpu.stands of ./lanes_state.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ./lanes_boots_at.bend as Ba
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def E(+e: Sh.Exp, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Mu():
  Me.Exp.eval(e, n, vs, bs)

# the word j of the slice
def W(+j: U32) -> Sh.Exp:
  Sh.Exp.at{0, Ma.Add(G.V(G.Base()), G.K(j))}

def word(+s: U32, +j: U32, +x: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +hb: Bt.Vars.has(vs, G.Base(), s), +hr: {Me.Read(bs, 0, U32.add(s, j)) == Some{x} : Mu()}) -> {E(W(j), n, vs, bs) == Some{x} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, G.Base(), 0), Some{s}, hb) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Some{U32.add(a, j)}), i => Me.Read(bs, 0, i)) == Some{x} : Mu()}
  hr

# where the lane has begun, the variable is the word
def kept(+f: U32, +j: U32, +e: Sh.Exp, +x: U32, +y: U32, +s: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +hu: Bt.Vars.has(vs, Ma.U(), f), +nz: {U32.is_eq(f, 0) == False{} : Bool}, +hb: Bt.Vars.has(vs, G.Base(), s), +hr: {Me.Read(bs, 0, U32.add(s, j)) == Some{x} : Mu()}, +he: {E(e, n, vs, bs) == Some{y} : Mu()}) -> {E(Sh.Exp.pick{G.V(Ma.U()), W(j), e}, n, vs, bs) == Some{x} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.U(), 0), Some{f}, hu) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, E(W(j), n, vs, bs), +b => Maybe.bind(&2, U32, U32, E(e, n, vs, bs), d => Some{Me.Pick(a, b, d)}))) == Some{x} : Mu()}
  %Equal.sym(Mu(), E(W(j), n, vs, bs), Some{x}, word(s, j, x, n, vs, bs, hb, hr)) : {Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, E(e, n, vs, bs), d => Some{Me.Pick(f, b, d)})) == Some{x} : Mu()}
  %Equal.sym(Mu(), E(e, n, vs, bs), Some{y}, he) : {Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(f, x, d)}) == Some{x} : Mu()}
  Equal.cong(U32, Mu(), z => Some{z}, Me.Pick(f, x, y), x, Ba.nonzero(f, nz, x, y))

# the start of the second half, for a lane that has not begun
def Half() -> Sh.Exp:
  Ma.Add(G.K(64), Ma.Shr(G.V(Ma.Two()), 1))

def half(+t: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +ht: Bt.Vars.has(vs, Ma.Two(), t)) -> {E(Half(), n, vs, bs) == Some{U32.add(64, O.Right(t, 1n))} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.Two(), 0), Some{t}, ht) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(Sh.Bin.shr{}, a, 1)), b => Some{U32.add(64, b)}) == Some{U32.add(64, O.Right(t, 1n))} : Mu()}
  {==}

# The code, part by part
# ----------------------

def C9() -> Sh.Code:
  Ma.Let(Ma.Acc(), Sh.Exp.pick{G.V(Ma.U()), W(10), G.K(4294967295)}, Ma.End())

def C8() -> Sh.Code:
  Ma.Let(Ma.Sp(), W(9), C9())

def C7() -> Sh.Code:
  Ma.Let(Ma.Alt(), Sh.Exp.pick{G.V(Ma.U()), W(8), Half()}, C8())

def C6() -> Sh.Code:
  Ma.Let(Ma.Fp(), Sh.Exp.pick{G.V(Ma.U()), W(7), G.K(64)}, C7())

def C5() -> Sh.Code:
  Ma.Let(Ma.Pc(), W(6), C6())

def C4() -> Sh.Code:
  Ma.Let(Ma.U(), W(7), C5())

def C3() -> Sh.Code:
  Ma.Let(Ma.Two(), Sh.Exp.at{3, G.K(4)}, C4())

def C2() -> Sh.Code:
  Ma.Let(Ma.Left(), G.V(G.Turns()), C3())

def same.code() -> {G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))) == Ma.Let(Ma.Run(), G.K(1), C2()) : Sh.Code}:
  {==}

# the words of the slice that the machine reads
def Reads(c: S.Cpu, +bs: Mm.Buffers, +s: U32) -> Data:
  match c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Gc.And({Me.Read(bs, 0, U32.add(s, 6)) == Some{pc} : Mu()}, Gc.And({Me.Read(bs, 0, U32.add(s, 7)) == Some{fp} : Mu()}, Gc.And({Me.Read(bs, 0, U32.add(s, 8)) == Some{alt} : Mu()}, Gc.And({Me.Read(bs, 0, U32.add(s, 9)) == Some{sp} : Mu()}, {Me.Read(bs, 0, U32.add(s, 10)) == Some{acc} : Mu()}))))

def Regs(c: S.Cpu, +vs: Xs()) -> Data:
  match c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Gc.And(Bt.Vars.has(vs, Ma.Pc(), pc), Gc.And(Bt.Vars.has(vs, Ma.Fp(), fp), Gc.And(Bt.Vars.has(vs, Ma.Alt(), alt), Gc.And(Bt.Vars.has(vs, Ma.Sp(), sp), Bt.Vars.has(vs, Ma.Acc(), acc)))))

def Next(+i: U32, +x: U32, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  K.P2(Bt.Vars.has(vs, i, x), Ag.Still(d, n, vs, bs))

def step(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +x: U32, +r: L.Room(vs), +k: L.Yes(L.Ok(i)), +o: L.Yes(L.Row.ok(d)), +f: L.Yes(Ag.Free(d, i)), +he: {E(e, n, vs, bs) == Some{x} : Mu()}, h: Ag.Still(Sh.Code.set{i, e, d}, n, vs, bs)) -> Next(i, x, d, n, vs, bs):
  Ag.still.first(i, e, d, n, vs, bs, x, r, k, o, f, he, h)

# what a pick gives, whatever the frame is
def picked(+f: U32, +j: U32, +e: Sh.Exp, +x: U32, +y: U32, +s: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +hu: Bt.Vars.has(vs, Ma.U(), f), +hb: Bt.Vars.has(vs, G.Base(), s), +hr: {Me.Read(bs, 0, U32.add(s, j)) == Some{x} : Mu()}, +he: {E(e, n, vs, bs) == Some{y} : Mu()}) -> {E(Sh.Exp.pick{G.V(Ma.U()), W(j), e}, n, vs, bs) == Some{Me.Pick(f, x, y)} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.U(), 0), Some{f}, hu) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, E(W(j), n, vs, bs), +b => Maybe.bind(&2, U32, U32, E(e, n, vs, bs), d => Some{Me.Pick(a, b, d)}))) == Some{Me.Pick(f, x, y)} : Mu()}
  %Equal.sym(Mu(), E(W(j), n, vs, bs), Some{x}, word(s, j, x, n, vs, bs, hb, hr)) : {Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, E(e, n, vs, bs), d => Some{Me.Pick(f, b, d)})) == Some{Me.Pick(f, x, y)} : Mu()}
  %Equal.sym(Mu(), E(e, n, vs, bs), Some{y}, he) : {Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(f, x, d)}) == Some{Me.Pick(f, x, y)} : Mu()}
  {==}

# the two that never depend on the frame
def Two.regs(c: S.Cpu, +vs: Xs()) -> Data:
  match c:
    case S.Cpu{+pc, _, _, +sp, _}:
      Gc.And(Bt.Vars.has(vs, Ma.Pc(), pc), Bt.Vars.has(vs, Ma.Sp(), sp))

# LEMMA. The same for a lane that may not have begun: what it says of pc and of the stack
def low(c: S.Cpu, +s: U32, +tn: U32, +t: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +hb: Bt.Vars.has(vs, G.Base(), s), +ht: Bt.Vars.has(vs, G.Turns(), tn), +hw: Bt.Vars.has(vs, Ma.Two(), t), +c4: {Me.Read(bs, 3, 4) == Some{t} : Mu()}, w: Reads(c, bs, s), +h: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), n, vs, bs)) -> Two.regs(c, vs):
  match c w:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, +a10}}}}:
      +p1 = step(Ma.Run(), G.K(1), C2(), n, vs, bs, 1, r, {==}, {==}, {==}, {==}, h)
      +p2 = step(Ma.Left(), G.V(G.Turns()), C3(), n, vs, bs, tn, r, {==}, {==}, {==}, ht, K.p2.snd(Bt.Vars.has(vs, Ma.Run(), 1), Ag.Still(C2(), n, vs, bs), p1))
      +p3 = step(Ma.Two(), Sh.Exp.at{3, G.K(4)}, C4(), n, vs, bs, t, r, {==}, {==}, {==}, c4, K.p2.snd(Bt.Vars.has(vs, Ma.Left(), tn), Ag.Still(C3(), n, vs, bs), p2))
      +p4 = step(Ma.U(), W(7), C5(), n, vs, bs, fp, r, {==}, {==}, {==}, word(s, 7, fp, n, vs, bs, hb, a7), K.p2.snd(Bt.Vars.has(vs, Ma.Two(), t), Ag.Still(C4(), n, vs, bs), p3))
      +hu = {K.p2.fst(Bt.Vars.has(vs, Ma.U(), fp), Ag.Still(C5(), n, vs, bs), p4) : Bt.Vars.has(vs, Ma.U(), fp)}
      +p5 = step(Ma.Pc(), W(6), C6(), n, vs, bs, pc, r, {==}, {==}, {==}, word(s, 6, pc, n, vs, bs, hb, a6), K.p2.snd(Bt.Vars.has(vs, Ma.U(), fp), Ag.Still(C5(), n, vs, bs), p4))
      +f = Me.Pick(fp, fp, 64)
      +p6 = step(Ma.Fp(), Sh.Exp.pick{G.V(Ma.U()), W(7), G.K(64)}, C7(), n, vs, bs, f, r, {==}, {==}, {==}, picked(fp, 7, G.K(64), fp, 64, s, n, vs, bs, hu, hb, a7, {==}), K.p2.snd(Bt.Vars.has(vs, Ma.Pc(), pc), Ag.Still(C6(), n, vs, bs), p5))
      +a = Me.Pick(fp, alt, U32.add(64, O.Right(t, 1n)))
      +p7 = step(Ma.Alt(), Sh.Exp.pick{G.V(Ma.U()), W(8), Half()}, C8(), n, vs, bs, a, r, {==}, {==}, {==}, picked(fp, 8, Half(), alt, U32.add(64, O.Right(t, 1n)), s, n, vs, bs, hu, hb, a8, half(t, n, vs, bs, hw)), K.p2.snd(Bt.Vars.has(vs, Ma.Fp(), f), Ag.Still(C7(), n, vs, bs), p6))
      +p8 = step(Ma.Sp(), W(9), C9(), n, vs, bs, sp, r, {==}, {==}, {==}, word(s, 9, sp, n, vs, bs, hb, a9), K.p2.snd(Bt.Vars.has(vs, Ma.Alt(), a), Ag.Still(C8(), n, vs, bs), p7))
      (K.p2.fst(Bt.Vars.has(vs, Ma.Pc(), pc), Ag.Still(C6(), n, vs, bs), p5), K.p2.fst(Bt.Vars.has(vs, Ma.Sp(), sp), Ag.Still(C9(), n, vs, bs), p8))

# LEMMA. s: where the slice starts. tn, t: the turns and the words two, as the host gives them
def regs(c: S.Cpu, +s: U32, +tn: U32, +t: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +hb: Bt.Vars.has(vs, G.Base(), s), +ht: Bt.Vars.has(vs, G.Turns(), tn), +hw: Bt.Vars.has(vs, Ma.Two(), t), +c4: {Me.Read(bs, 3, 4) == Some{t} : Mu()}, w: Reads(c, bs, s), nz: S.Placed(c), +h: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), n, vs, bs)) -> Regs(c, vs):
  match c w nz:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, +a10}}}} +nz:
      +p1 = step(Ma.Run(), G.K(1), C2(), n, vs, bs, 1, r, {==}, {==}, {==}, {==}, h)
      +p2 = step(Ma.Left(), G.V(G.Turns()), C3(), n, vs, bs, tn, r, {==}, {==}, {==}, ht, K.p2.snd(Bt.Vars.has(vs, Ma.Run(), 1), Ag.Still(C2(), n, vs, bs), p1))
      +p3 = step(Ma.Two(), Sh.Exp.at{3, G.K(4)}, C4(), n, vs, bs, t, r, {==}, {==}, {==}, c4, K.p2.snd(Bt.Vars.has(vs, Ma.Left(), tn), Ag.Still(C3(), n, vs, bs), p2))
      +p4 = step(Ma.U(), W(7), C5(), n, vs, bs, fp, r, {==}, {==}, {==}, word(s, 7, fp, n, vs, bs, hb, a7), K.p2.snd(Bt.Vars.has(vs, Ma.Two(), t), Ag.Still(C4(), n, vs, bs), p3))
      +hu = {K.p2.fst(Bt.Vars.has(vs, Ma.U(), fp), Ag.Still(C5(), n, vs, bs), p4) : Bt.Vars.has(vs, Ma.U(), fp)}
      +p5 = step(Ma.Pc(), W(6), C6(), n, vs, bs, pc, r, {==}, {==}, {==}, word(s, 6, pc, n, vs, bs, hb, a6), K.p2.snd(Bt.Vars.has(vs, Ma.U(), fp), Ag.Still(C5(), n, vs, bs), p4))
      +p6 = step(Ma.Fp(), Sh.Exp.pick{G.V(Ma.U()), W(7), G.K(64)}, C7(), n, vs, bs, fp, r, {==}, {==}, {==}, kept(fp, 7, G.K(64), fp, 64, s, n, vs, bs, hu, nz, hb, a7, {==}), K.p2.snd(Bt.Vars.has(vs, Ma.Pc(), pc), Ag.Still(C6(), n, vs, bs), p5))
      +p7 = step(Ma.Alt(), Sh.Exp.pick{G.V(Ma.U()), W(8), Half()}, C8(), n, vs, bs, alt, r, {==}, {==}, {==}, kept(fp, 8, Half(), alt, U32.add(64, O.Right(t, 1n)), s, n, vs, bs, hu, nz, hb, a8, half(t, n, vs, bs, hw)), K.p2.snd(Bt.Vars.has(vs, Ma.Fp(), fp), Ag.Still(C7(), n, vs, bs), p6))
      +p8 = step(Ma.Sp(), W(9), C9(), n, vs, bs, sp, r, {==}, {==}, {==}, word(s, 9, sp, n, vs, bs, hb, a9), K.p2.snd(Bt.Vars.has(vs, Ma.Alt(), alt), Ag.Still(C8(), n, vs, bs), p7))
      +p9 = step(Ma.Acc(), Sh.Exp.pick{G.V(Ma.U()), W(10), G.K(4294967295)}, Ma.End(), n, vs, bs, acc, r, {==}, {==}, {==}, kept(fp, 10, G.K(4294967295), acc, 4294967295, s, n, vs, bs, hu, nz, hb, a10, {==}), K.p2.snd(Bt.Vars.has(vs, Ma.Sp(), sp), Ag.Still(C9(), n, vs, bs), p8))
      (K.p2.fst(Bt.Vars.has(vs, Ma.Pc(), pc), Ag.Still(C6(), n, vs, bs), p5), (K.p2.fst(Bt.Vars.has(vs, Ma.Fp(), fp), Ag.Still(C7(), n, vs, bs), p6), (K.p2.fst(Bt.Vars.has(vs, Ma.Alt(), alt), Ag.Still(C8(), n, vs, bs), p7), (K.p2.fst(Bt.Vars.has(vs, Ma.Sp(), sp), Ag.Still(C9(), n, vs, bs), p8), K.p2.fst(Bt.Vars.has(vs, Ma.Acc(), acc), Ag.Still(Ma.End(), n, vs, bs), p9)))))
