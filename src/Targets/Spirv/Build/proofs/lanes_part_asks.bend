# The lane at the question for an input
# =====================================
#
# For the laws of ./lanes_done_parts.bend. FACT both: the program knows how many pages there are. LEMMA goes: the lane in front of the instruction 0 of Turn.out makes its turn, and then the goal of Asks.law holds.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Bb
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_floor.bend as Fe
import ../../Link/proofs/lane_start.bend as Lt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn.bend as Tu
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/host/low.bend as Lof
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/step.bend as Ms
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lane_done_way.bend as Dl
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_now.bend as N
import ./lanes_part_ask.bend as Pa
import ./lanes_part_calm.bend as Cm
import ./lanes_part_grow.bend as Pg
import ./lanes_part_op.bend as Po
import ./lanes_part_step.bend as Ps
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_turn_reads.bend as Re
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X

def Mu() -> Data:
  Maybe<&2, U32>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Bs() -> Data:
  List<&2, Word(8n)>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The counts of pages
# -------------------

def count(+v: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: Ls.Counts(True{}, v, b, i, p)) -> Wy.Count.true(v, Ls.At(1n+i), b):
  (+q, (_, (+l, (s, (_, (h, _)))))) = c
  (U32.from_nat(q), (h, (Pg.few.word(q, l), s)))

def first(+v: Mm.Buffers, c: Wy.Count.true(v, 34, 1)) -> N.Counted(v):
  (+p, (+r, (+l, +s))) = c
  (p, (U32.mul(p, 16384), (r, (s, (l, {==})))))

# FACT
def both(+ev: I.Env, st: I.St, +v: Mm.Buffers, +hh: {Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, x: Lt.Stands(ev, st, v)) -> Dp.Both(v):
  match st x:
    case I.St{+ws, +gs, +p} Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{c, Tuple{_, d}}}}, _}}}:
      (first(v, count(v, 1, Nms.n16(), p, Ls.counts.mine(Lr.Nums.has_host(I.Env.n(ev)), hh, v, 1, Nms.n16(), p, c))),
        count(v, 2, Nms.n18(), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), Ls.counts.mine(Lr.Nums.has_host(I.Env.n(ev)), hh, v, 2, Nms.n18(), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), d)))

# In front of the question
# ------------------------

def Put() -> Cd.Instr:
  Cd.Instr{Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}}

def Next(d: S.Cpu) -> S.Cpu:
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      S.Cpu{U32.add(pc, 4), fp, alt, sp, acc}

def Front(+d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Lr.Nums, n => Hp.Ex(U32, pc => Hp.Ex(U32, fp => Hp.Ex(U32, alt => Hp.Ex(U32, kc => Gc.And({d == S.Cpu{pc, fp, alt, 0, 4294967295} : S.Cpu}, Bb.Block(Con{Put(), Dp.Turn.code(1n)}, n, v, pc, kc)))))))

# the memory: no question is open, and the counts are true
def Still(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Pg.One(two, v), Lof.Big(v)), Gc.And(Gc.And(S.Control.is(v, 0, 0), S.Control.is(v, 5, 0)), Dp.Both(v)))

def front(+ev: I.Env, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, x: Dp.Code.at(ev, 0n, Nil{}, st, d, v)) -> Front(d, v):
  (+b, (+pc, (+kc, (_, (_, (k, c)))))) = x
  (I.Env.n(I.Env.at(ev, Lk.Fn.turn())), (pc, (Gr.U(Fr.Fp(0n, I.Env.top(ev), b)), (Gr.U(Fr.Alt(0n, I.Env.top(ev), b)), (kc, (c, k))))))

def next.at(+ev: I.Env, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, +b: Bool, +pc: U32, s: Gc.And(Lt.Stands(ev, st, v), I.Env.pe(ev, v)), c: {d == S.Cpu{pc, Gr.U(Fr.Fp(0n, I.Env.top(ev), b)), Gr.U(Fr.Alt(0n, I.Env.top(ev), b)), 0, 4294967295} : S.Cpu},
  k: Hp.Ex(U32, k2 => Bb.Block(Dp.Turn.code(1n), I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v, U32.add(pc, 4), k2))) -> Dp.Code.at(ev, 1n, Nil{}, st, Next(d), v):
  (+k2, t) = k
  (b, (U32.add(pc, 4), (k2, (s, (Unit{}, (t, Equal.cong(S.Cpu, S.Cpu, y => Next(y), d, S.Cpu{pc, Gr.U(Fr.Fp(0n, I.Env.top(ev), b)), Gr.U(Fr.Alt(0n, I.Env.top(ev), b)), 0, 4294967295}, c)))))))

def next.code(+ev: I.Env, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, x: Dp.Code.at(ev, 0n, Nil{}, st, d, v)) -> Dp.Code.at(ev, 1n, Nil{}, st, Next(d), v):
  (+b, (+pc, (+kc, (s, (_, (k, c)))))) = x
  next.at(ev, st, d, v, b, pc, s, c, Pa.block.next(Put(), Dp.Turn.code(1n), I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v, pc, kc, k))

def still.of(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +hh: {Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, +x: Lt.Stands(ev, st, v)) -> Still(Nat.double(I.Env.top(ev)), v):
  ((+sz, +fit), ((r0, (_, (r5, _))), _)) = x
  (((sz, fit), Fe.big(v, I.Env.top(ev), sz, fit)), ((r0, r5), both(ev, st, v, hh, x)))

def still(+ev: I.Env, +i: Nat, +ws: List<&2, Nt.Wd>, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, +hh: {Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, x: Dp.Code.at(ev, i, ws, st, d, v)) -> Still(Nat.double(I.Env.top(ev)), v):
  (_, (_, (_, ((+s, _), _)))) = x
  still.of(ev, st, v, hh, s)

def still.env(+g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>, +i: Nat, +ws: List<&2, Nt.Wd>, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, k: Cm.Known(g, fx, ds), +x: Dp.Code.at(Dp.Env(g, fx, ds), i, ws, st, d, v)) -> Still(N.Prog.two(g), v):
  ((+a, _), +c) = k
  %Equal.sym(Nat, N.Prog.two(g), Nat.double(I.Env.top(Dp.Env(g, fx, ds))), c) : Still(_, v)
  still(Dp.Env(g, fx, ds), i, ws, st, d, v, a, x)

# FACT
def rests.still(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +i: Nat, +d: S.Cpu, +v: Mm.Buffers, x: Dp.Rests(z, f, i, d, v)) -> Still(N.Prog.two(X.Fixed.g(z)), v):
  match x:
    case Tuple{_, Tuple{+ds, Tuple{_, Tuple{_, Tuple{+us, Tuple{+m, Tuple{+r, Tuple{+pg, Tuple{_, Tuple{_, Tuple{Tuple{+c, Tuple{_, +o}}, _}}}}}}}}}}}:
      still.env(X.Fixed.g(z), X.Fixed.x(z), ds, i, Nil{}, I.St{m, Dl.Regs(r, us), pg}, d, v, Cm.known(X.Fixed.g(z), X.Fixed.x(z), ds, v, o), c)

def rests.front(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, x: Dp.Rests(z, f, 0n, d, v)) -> Front(d, v):
  match x:
    case Tuple{_, Tuple{+ds, Tuple{_, Tuple{_, Tuple{+us, Tuple{+m, Tuple{+r, Tuple{+pg, Tuple{_, Tuple{_, Tuple{Tuple{c, _}, _}}}}}}}}}}}:
      front(Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), I.St{m, Dl.Regs(r, us), pg}, d, v, c)

def rests.next(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, x: Dp.Rests(z, f, 0n, d, v)) -> Dp.Rests(z, f, 1n, Next(d), v):
  match x:
    case Tuple{g, Tuple{+ds, Tuple{+l, Tuple{+wa, Tuple{+us, Tuple{+m, Tuple{+r, Tuple{+pg, Tuple{+new, Tuple{+old, Tuple{Tuple{c, more}, o}}}}}}}}}}}:
      (g, (ds, (l, (wa, (us, (m, (r, (pg, (new, (old, ((next.code(Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), I.St{m, Dl.Regs(r, us), pg}, d, v, c), more), o)))))))))))

# The turn
# --------

def status(+d: S.Cpu, +u: Mm.Buffers, +a: S.Control.is(u, 0, 1)) -> Sy.Status(d, u, False{}):
  %Equal.sym(Mu(), Me.Read(u, 0, 0), Some{1}, a) : {Sy.Status.of(_, False{}, Ru.Asks.of(_, Some{Sy.Cpu.fp(d)}, Me.Read(u, 0, 3), Me.Read(u, 0, 5))) == True{} : Bool}
  {==}

def host(+p: Dw.Part, +waits: Bool, +n: Lr.Nums, +pc: U32, +fp: U32, +alt: U32, +acc: U32, +kc: U32, +v: Mm.Buffers, +f: Re.Fits(Dw.Part.two(p)), +z0: S.Control.is(v, 0, 0), +h: Lof.Big(v), +b: Bb.Block(Con{Put(), Dp.Turn.code(1n)}, n, v, pc, kc), +g: Dw.Gate(p, S.Cpu{pc, fp, alt, 0, acc}), a: S.Control.is(Pa.Ask(v), 0, 1), l: Gc.And(Lof.Lows(Pa.Three(), v, Pa.Ask(v)), Lof.Big(Pa.Ask(v))), +rg: Dp.Regs(Dw.call.of(p), v)) ->
  Gc.And(Ps.Turn(p, waits, S.Cpu{pc, fp, alt, 0, acc}, v, S.Cpu{U32.add(pc, 4), fp, alt, 0, acc}, Pa.Ask(v)), Ps.Bare.at(S.Cpu{pc, fp, alt, 0, acc}, v)):
  (+lo, _) = l
  +t = Gr.U(Dw.Part.two(p))
  +v1 = Sv.Spirv.with_control(v, 3, 0)
  +v2 = Sv.Spirv.with_control(v1, 4, 0)
  +b1 = {Pa.big.on(v, 3, 0, {==}, h) : Lof.Big(v1)}
  +b2 = {Pa.big.on(v1, 4, 0, {==}, b1) : Lof.Big(v2)}
  +i = {Tu.host.zero.ins(t, Dp.Turn.code(1n), n, v, pc, kc, fp, b) : Ms.Ins(t, v, pc, fp, 70, 0, 1, 0, 0, 0, 0)}
  Po.turn(p, waits, 70, pc, fp, alt, acc, v, True{}, U32.add(pc, 4), fp, alt, 0, acc, Pa.Ask(v), 0, 1, 0, 0, 0, 0, f, z0, (({==}, {==}), (({==}, {==}), ({==}, ({==}, ({==}, {==}))))), i,
    D.none(70, t, pc, fp, alt, 0, acc, 0, 1, 0, 0, 0, 0, v, True{}, U32.add(pc, 4), fp, alt, 0, acc, 1, 0, 0, fp, Pa.Ask(v), i,
      Ch.host(t, pc, fp, alt, 0, acc, 0, 1, 0, 0, 0, 0, v, v1, v2, Pa.Ask(v), Lof.wrote(v, 3, 0, h, {==}), Lof.wrote(v1, 4, 0, b1, {==}), Lof.wrote(v2, 0, 1, b2, {==})), ({==}, {==})),
    Pa.mild(v, lo), status(S.Cpu{U32.add(pc, 4), fp, alt, 0, acc}, Pa.Ask(v), a), g, rg)
