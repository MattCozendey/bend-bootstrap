# The turn behind the end of a run
# ================================
#
# LAW: Past.law of ./lanes_solo_result.bend. When the run of the call has its end, the first lane goes from there to the host with the turns of ./lanes_solo_out.bend, and on the way the host may take its steps (Ov.Ups of ./lanes_over_run.bend).
# At each place of this way there is one more turn: it stays in the call, and it says 6 only when the run is stuck.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/decode.bend as De
import ../../Link/impl.bend as Lk
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/step.bend as Ms
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/may_loose.bend as Lo
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/tests.bend as Mt
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/may_slots.bend as Sls
import ../../Link/proofs/turn.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_track.bend as Tr
import ./lanes_turn_reads.bend as Tr2
import ./lanes_over_run.bend as Ov
import ./lanes_next_turn.bend as Nx
import ./lanes_follow_keeps.bend as Fk
import ./lanes_host_ins.bend as H
import ./lanes_big.bend as Bg
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_out.bend as Ou

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# What a step leaves
# ------------------

# the program, and the size of the control buffer
def Stay(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Mb()}, {W.Size(w, 0) == W.Size(v, 0) : Mu()})

def stay.trans(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Stay(u, v), b: Stay(v, w)) -> Stay(u, w):
  (a1, a2) = a
  (b1, b2) = b
  (Equal.trans(Mb(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), b1, a1), Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), W.Size(u, 0), b2, a2))

def stay.turn(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)) -> Stay(v, u):
  match s:
    case Tuple{+us, Tuple{+ws, Tuple{_, Tuple{Tuple{_, +run}, _}}}}:
      (Ca.kept(us, v, ws, u, run), Fk.run.size(us, v, ws, u, run, 0))

def stay.size(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> {W.Size(w, 0) == W.Size(v, 0) : Mu()}:
  (_, (_, a)) = h
  a

def stay.host(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +h: N.Break.puts(v, w, two)) -> Stay(v, w):
  (Ov.host.code(v, w, two, h), stay.size(v, w, two, h))

def over.below(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), o: Nx.Over(d, v), s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)) -> Ov.Below(d1):
  match o:
    case Inl{r}:
      Ov.ret.turn(two, d, v, d1, u, gs, r, s)
    case Inr{x}:
      Ov.exit.turn(two, d, v, d1, u, gs, x, s)

def over.turn(+d1: S.Cpu, +u: Mm.Buffers, b: Ov.Below(d1), h: N.Within.call(d1, u)) -> Nx.Over(d1, u):
  match h:
    case Inl{a}:
      Ov.below.not(Nx.Over(d1, u), d1, b, a)
    case Inr{e}:
      Inr{e}

def over.bulk(-X: Type, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d3: S.Cpu, +w: Mm.Buffers, o: Nx.Over(d, v), s: Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d1, u, gs)) -> X:
  match o:
    case Inl{r}:
      Ov.ret.bulk(X, two, d, v, d1, u, gs, d3, w, r, s)
    case Inr{x}:
      Ov.exit.bulk(X, two, d, v, d1, u, gs, d3, w, x, s)

def over.host(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +h: N.Break.puts(v, w, two), o: Nx.Over(d, v)) -> Nx.Over(d, w):
  match o:
    case Inl{r}:
      Inl{Ov.ret.host(d, v, w, Ov.host.code(v, w, two, h), r)}
    case Inr{x}:
      Inr{Ov.exit.host(d, v, w, Ov.host.code(v, w, two, h), Ov.host.open(v, w, two, h), x)}

# LEMMA: so the whole way leaves them
def back(q: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +o: Nx.Over(d, v), h: Ov.Ups(q, two, d, v, zh, vh)) -> Stay(v, vh):
  match q h:
    case Nil{} Tuple{_, +b}:
      %Equal.sym(Mm.Buffers, vh, v, b) : Stay(v, _)
      ({==}, {==})
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+s, Tuple{up, h}}}}}:
      stay.trans(v, y, vh, stay.turn(two, d, v, d1, y, gs, s), back(rest, two, d1, y, zh, vh, over.turn(d1, y, over.below(two, d, v, d1, y, gs, o, s), up), h))
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      over.bulk(Stay(v, vh), two, d, v, d1, y, gs, d3, w, o, s)
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{Tuple{Tuple{+a, _}, +s}, Tuple{_, h}}}}}:
      stay.trans(v, y, vh, stay.host(v, y, two, s), back(rest, two, d1, y, zh, vh, over.host(two, d1, v, y, s, (%Equal.sym(S.Cpu, d1, d, a) : Nx.Over(_, v); o)), h))

# What is there
# -------------

def code.of(+v: Mm.Buffers, +w: Mm.Buffers, s: Stay(v, w)) -> {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Mb()}:
  (a, _) = s
  a

def told(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +e: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Mb()}, h: F.At(v, 3, i, x)) -> F.At(w, 3, i, x):
  Equal.trans(Mu(), Me.Read(w, 3, i), Me.Read(v, 3, i), Some{x}, Sp.reads(w, v, 3, i, e), h)

def room.stay(+tp: Nat, +v: Mm.Buffers, +w: Mm.Buffers, s: Stay(v, w), h: Fr.Room(v, tp)) -> Fr.Room(w, tp):
  match s h:
    case Tuple{+e3, +e0} Tuple{Tuple{+z, Tuple{+sz, rest}}, +r}:
      ((z, (Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), Some{Gr.U(z)}, e0, sz), rest)), told(v, w, 4, U32.from_nat(Nat.double(tp)), e3, r))

def env.stay(+tp: Nat, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +s: Stay(v, w), b: Bg.Big(w), h: Ou.Env(tp, two, v)) -> Ou.Env(tp, two, w):
  (a, (c, _)) = h
  (room.stay(tp, v, w, s, a), (told(v, w, 4, Gr.U(two), code.of(v, w, s), c), b))

def env.big(+tp: Nat, +two: Nat, +v: Mm.Buffers, h: Ou.Env(tp, two, v)) -> Bg.Big(v):
  (_, (_, b)) = h
  b

def env.room(+tp: Nat, +two: Nat, +v: Mm.Buffers, h: Ou.Env(tp, two, v)) -> Fr.Room(v, tp):
  (a, _) = h
  a

def env.word(+tp: Nat, +two: Nat, +v: Mm.Buffers, h: Ou.Env(tp, two, v)) -> F.At(v, 3, 4, Gr.U(two)):
  (_, (a, _)) = h
  a

# The instruction there
# ---------------------

# the number at pc
def Op(+v: Mm.Buffers, +pc: U32, +n: U32) -> Data:
  Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, pc) == Some{k} : Mu()}, {U32.and(k, 127) == U32.and(n, 127) : U32}))

def op.of(+two: U32, +v: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, h: Ms.Ins(two, v, pc, fp, n, e, d, xl, xh, yl, yh)) -> Op(v, pc, n):
  (+c, (_, (_, (_, (_, ((a, _), ((+b, _), _))))))) = h
  (c, (a, (%b : {U32.and(c, 127) == U32.and(_, 127) : U32}; Equal.sym(U32, U32.and(U32.and(c, 255), 127), U32.and(c, 127), Ce.u32.and.assoc(c, 255, 127)))))

def exits.load(+pc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, h: Op(v, pc, 41)) -> N.Exits(S.Cpu{pc, fp, alt, 0, acc}, v):
  (+k, (+a, +b)) = h
  ({==}, Inr{(k, (a, Inl{b}))})

def exits.test(+pc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, +neg: Bool, +e: {U32.and(Mt.Test(0, neg), 127) == 0 : U32}, h: Op(v, pc, Mt.Test(0, neg))) -> N.Exits(S.Cpu{pc, fp, alt, 0, acc}, v):
  (+k, (+a, +b)) = h
  ({==}, Inr{(k, (a, Inr{Inl{Equal.trans(U32, U32.and(k, 127), U32.and(Mt.Test(0, neg), 127), 0, b, e)}}))})

def exits.host(+pc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, h: Op(v, pc, 70)) -> N.Exits(S.Cpu{pc, fp, alt, 0, acc}, v):
  (+k, (+a, +b)) = h
  ({==}, Inr{(k, (a, Inr{Inr{b}}))})

def load(+n: Lr.Nums, +two: Nat, +x: U32, +d: U32, +rest: List<&2, Cd.Instr>, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, bl: Bl.Block(Con{Cd.Instr{Ma.Op.load{}, Cd.Const(x, 0), Cd.Zero(), 0, Cd.Word32.k{d}}, rest}, n, v, pc, kc)) -> N.Exits(S.Cpu{pc, fp, alt, 0, acc}, v):
  exits.load(pc, fp, alt, acc, v, op.of(Gr.U(two), v, pc, fp, 41, 0, d, x, 0, 0, 0, Tu.load.const.ins(Gr.U(two), x, d, rest, n, v, pc, kc, fp, bl)))

def host(+n: Lr.Nums, +two: Nat, +d: U32, +rest: List<&2, Cd.Instr>, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, bl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{d}}, rest}, n, v, pc, kc)) -> N.Exits(S.Cpu{pc, fp, alt, 0, acc}, v):
  exits.host(pc, fp, alt, acc, v, op.of(Gr.U(two), v, pc, fp, 70, 0, d, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), 0, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), 0, Tu.stop.ins(Gr.U(two), d, rest, n, v, pc, kc, fp, bl)))

def test(+n: Lr.Nums, +tp: Nat, +two: Nat, +neg: Bool, +x: U32, +d: U32, +rest: List<&2, Cd.Instr>, +q: U32, +pc: U32, +kc: U32, +alt: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, +e: {U32.and(Mt.Test(0, neg), 127) == 0 : U32}, +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)),
  bl: Bl.Block(Con{Cd.Instr{Bool.pick(Ma.Op, neg, Ma.Op.no{Ma.Op.eq{}}, Ma.Op.eq{}), Cd.Local(2n), Cd.Const(x, 0), 0, Cd.Word32.k{d}}, rest}, n, v, pc, kc), hs: W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), q, 0)) -> N.Exits(S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, 0, acc}, v):
  +f = {Fr.Fp(0n, tp, bank) : Nat}
  +uf = {U32.from_nat(f) : U32}
  exits.test(pc, uf, alt, acc, v, neg, e, op.of(Gr.U(two), v, pc, uf, Mt.Test(0, neg), 0, d, q, 0, x, 0, Tu.test.eq.ins(Gr.U(two), neg, 2n, x, 0, d, rest, n, v, pc, kc, uf, q, 0, Tu.holds.local.arg(Gr.U(two), 2n, f, 0, pc, v, q, 0, hs, Sls.local.loads(v, tp, Gr.U(two), 0n, bank, 2n, r4, ro, {==}, t3)), bl)))

def in.exits(x: Ou.Spot, +n: Lr.Nums, +tp: Nat, +two: Nat, +pc: U32, +kc: U32, +alt: U32, +acc: U32, +bank: Bool, +v: Mm.Buffers, i: Ou.Inside(x), +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)), bl: Bl.Block(Ou.Code(x), n, v, pc, kc),
  hs: W.Holds(v, 0, Ls.At(Nat.add(Fr.Fp(0n, tp, bank), 2n)), Ou.Has(x), 0)) -> N.Exits(S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, 0, acc}, v):
  match x i bl hs:
    case Ou.Spot.back{_} i _ _:
      Empty.absurd(N.Exits(S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, 0, acc}, v), i)
    case Ou.Spot.one{_} _ bl _:
      load(n, two, 0, 3, Tu.Turn.xs10(), pc, kc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, acc, v, bl)
    case Ou.Spot.two{_} _ bl _:
      load(n, two, 4, 4, Tu.Turn.xs11(), pc, kc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, acc, v, bl)
    case Ou.Spot.none{+q} _ bl hs:
      test(n, tp, two, True{}, 0, 20, Tu.Turn.xs12(), Ou.Says(q), pc, kc, alt, acc, bank, v, {==}, t3, ro, r4, bl, hs)
    case Ou.Spot.memory{+q} _ bl hs:
      test(n, tp, two, True{}, 1, 24, Tu.Turn.xs13(), Ou.Says(q), pc, kc, alt, acc, bank, v, {==}, t3, ro, r4, bl, hs)
    case Ou.Spot.more{} _ bl hs:
      test(n, tp, two, False{}, 3, 16, Tu.Turn.xs14(), 2, pc, kc, alt, acc, bank, v, {==}, t3, ro, r4, bl, hs)
    case Ou.Spot.six{} _ bl _:
      host(n, two, 6, Tu.Turn.xs18(), pc, kc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, acc, v, bl)
    case Ou.Spot.five{} _ bl _:
      host(n, two, 5, Nil{}, pc, kc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, acc, v, bl)
    case Ou.Spot.trap{} i _ _:
      Empty.absurd(N.Exits(S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, 0, acc}, v), i)
    case Ou.Spot.end{} i _ _:
      Empty.absurd(N.Exits(S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, 0, acc}, v), i)

def of.in(x: Ou.Spot, +n: Lr.Nums, +tp: Nat, +two: Nat, z: S.Cpu, +v: Mm.Buffers, i: Ou.Inside(x), +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)), h: Ou.In(n, tp, Ou.Code(x), Ou.Has(x), z, v)) -> N.Exits(z, v):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+bank, Tuple{+kc, Tuple{Tuple{+e1, Tuple{_, +e3}}, Tuple{Tuple{+bl, +hs}, _}}}}:
      %Equal.sym(U32, fp, U32.from_nat(Fr.Fp(0n, tp, bank)), e1) : N.Exits(S.Cpu{pc, _, alt, sp, acc}, v)
      %Equal.sym(U32, sp, 0, e3) : N.Exits(S.Cpu{pc, U32.from_nat(Fr.Fp(0n, tp, bank)), alt, _, acc}, v)
      in.exits(x, n, tp, two, pc, kc, alt, acc, bank, v, i, t3, ro, r4, bl, hs)

def trap.exits(+n: Lr.Nums, +two: Nat, z: S.Cpu, +v: Mm.Buffers, h: Ou.Said(n, Tu.Turn.xs18(), 6, z, v)) -> N.Exits(z, v):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{Tuple{+e, _}, Tuple{+kc, bl}}:
      %Equal.sym(U32, sp, 0, e) : N.Exits(S.Cpu{pc, fp, alt, _, acc}, v)
      host(n, two, 5, Nil{}, pc, kc, fp, alt, acc, v, bl)

def end.exits(+n: Lr.Nums, z: S.Cpu, +v: Mm.Buffers, h: Ou.Said(n, Nil{}, 5, z, v)) -> N.Exits(z, v):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{Tuple{+e, a}, _}:
      (e, Inl{a})

# behind the return
def exits(x: Ou.Spot, +n: Lr.Nums, +tp: Nat, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +t3: Gc.Le(3n, tp), +ro: Fr.Room(v, tp), +r4: F.At(v, 3, 4, Gr.U(two)), h: Ou.At(n, tp, two, Ou.Next(x), z, v)) -> N.Exits(z, v):
  match x h:
    case Ou.Spot.back{+q} h:
      of.in(Ou.Spot.one{q}, n, tp, two, z, v, Unit{}, t3, ro, r4, h)
    case Ou.Spot.one{+q} h:
      of.in(Ou.Spot.two{q}, n, tp, two, z, v, Unit{}, t3, ro, r4, h)
    case Ou.Spot.two{+q} h:
      of.in(Ou.Spot.none{q}, n, tp, two, z, v, Unit{}, t3, ro, r4, h)
    case Ou.Spot.none{+q} h:
      of.in(Ou.Spot.memory{q}, n, tp, two, z, v, Unit{}, t3, ro, r4, h)
    case Ou.Spot.memory{True{}} h:
      of.in(Ou.Spot.five{}, n, tp, two, z, v, Unit{}, t3, ro, r4, h)
    case Ou.Spot.memory{False{}} h:
      of.in(Ou.Spot.more{}, n, tp, two, z, v, Unit{}, t3, ro, r4, h)
    case Ou.Spot.more{} h:
      of.in(Ou.Spot.six{}, n, tp, two, z, v, Unit{}, t3, ro, r4, h)
    case Ou.Spot.six{} h:
      trap.exits(n, two, z, v, h)
    case Ou.Spot.five{} h:
      end.exits(n, z, v, h)
    case Ou.Spot.trap{} h:
      end.exits(n, z, v, h)
    case Ou.Spot.end{} h:
      end.exits(n, z, v, h)
