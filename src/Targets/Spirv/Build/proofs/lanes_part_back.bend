# Back to the start of Turn.out
# =============================
#
# For the laws of ./lanes_done_parts.bend. Behind the question 3 the instruction 15 of Turn.out jumps to its start. LEMMA back: the lane in front of that jump makes this turn, and then it is at the start.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/own/last.bend as La
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Bb
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Lt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/turn.bend as Tu
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/step.bend as Ms
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lane_done_way.bend as Dl
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_link.bend as Ln
import ./lanes_now.bend as N
import ./lanes_part_op.bend as Po
import ./lanes_part_step.bend as Ps
import ./lanes_program.bend as Pr
import ./lanes_says.bend as Sy
import ./lanes_solo_call.bend as Ca
import ./lanes_state.bend as S
import ./lanes_turn_reads.bend as Re
import ./lanes_words.bend as Lw
import ./lanes_x2.bend as X

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Where Turn.out is
# -----------------

def Begin(+n: Lr.Nums, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, at => Gc.And(Lr.Place.at(n, Lk.Fn.turn(), at), Hp.Ex(U32, kc => Bb.Block(Dp.Turn.code(0n), n, v, U32.add(at, 1), kc))))

def begin.of(n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, h: Pr.Turn.in(n, v)) -> Begin(Lr.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), Lr.Marks.at(Ln.Marks(ms), Lk.Fn.turn())}, v):
  match n h:
    case Lr.Nums{+ps, +ls, +mm} Tuple{+at, Tuple{p, b}}:
      (at, (p, (U32.add(U32.add(at, 1), 76), b)))

def loaded.turn(fx: Ss.Fix, +bs: Pr.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, h: Pr.Loaded(fx, bs, n, y, top, two, ms, v)) -> Pr.Turn.in(n, v):
  match fx h:
    case Ss.Fix{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{_, t}, _}}}:
      t

# FACT
def begin(g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>, +v: Mm.Buffers, h: Ca.Home(g, fx, v)) -> Begin(I.Env.n(I.Env.at(Dp.Env(g, fx, ds), Lk.Fn.turn())), v):
  match g h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{Tuple{l, _}, _}:
      begin.of(n, ms, v, loaded.turn(fx, ps, n, y, top, two, ms, v, l))

# The jump
# --------

def Back() -> Cd.Instr:
  Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}}

def Any() -> U32:
  De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0)

def some.frame(+n: Nat, +f: {Nm.fits(Nms.n32(), 1n+n) == True{} : Bool}) -> {U32.is_eq(Gr.U(1n+n), 0) == False{} : Bool}:
  %Nm.u32.from(1n+n) : {U32.is_eq(_, 0) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(1n+n), 0), Nat.is_eq(U32.to_nat(U32.from_nat(1n+n)), 0n), Na.eq.to(U32.from_nat(1n+n), 0)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+n)), 1n+n, U321.to.from(1n+n, f)) : {Nat.is_eq(_, 0n) == False{} : Bool}
  {==}

def status(+d: S.Cpu, +u: Mm.Buffers, +z: S.Control.is(u, 0, 0), +n: {U32.is_eq(Sy.Cpu.fp(d), 0) == False{} : Bool}) -> Sy.Status(d, u, False{}):
  %Equal.sym(Mu(), Me.Read(u, 0, 0), Some{0}, z) : {Sy.Status.of(_, False{}, Ru.Asks.of(_, Some{Sy.Cpu.fp(d)}, Me.Read(u, 0, 3), Me.Read(u, 0, 5))) == True{} : Bool}
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(Sy.Cpu.fp(d), 0), False{}, n)

def jump(+p: Dw.Part, +waits: Bool, +n: Lr.Nums, +rest: List<&2, Cd.Instr>, +at: U32, +pc: U32, +fp: U32, +alt: U32, +acc: U32, +kc: U32, +v: Mm.Buffers, +f: Re.Fits(Dw.Part.two(p)), +z0: S.Control.is(v, 0, 0), +pl: Lr.Place.at(n, Lk.Fn.turn(), at), +b: Bb.Block(Con{Back(), rest}, n, v, pc, kc), +g: Dw.Gate(p, S.Cpu{pc, fp, alt, 0, acc}), +k: {U32.is_eq(alt, 0) == False{} : Bool}, +rg: Dp.Regs(Dw.call.of(p), v)) ->
  Gc.And(Ps.Turn(p, waits, S.Cpu{pc, fp, alt, 0, acc}, v, S.Cpu{U32.add(at, 1), alt, fp, 0, acc}, v), Ps.Bare.at(S.Cpu{pc, fp, alt, 0, acc}, v)):
  +t = Gr.U(Dw.Part.two(p))
  +i = {Tu.jump.fn.ins(t, at, rest, n, v, pc, kc, fp, pl, b) : Ms.Ins(t, v, pc, fp, 62, 0, at, Any(), 0, Any(), 0)}
  Po.turn(p, waits, 62, pc, fp, alt, acc, v, False{}, U32.add(at, 1), alt, fp, 0, acc, v, 0, at, Any(), 0, Any(), 0, f, z0, (({==}, {==}), (({==}, {==}), ({==}, ({==}, ({==}, {==}))))), i,
    D.none(62, t, pc, fp, alt, 0, acc, 0, at, Any(), 0, Any(), 0, v, False{}, U32.add(at, 1), alt, fp, 0, acc, 0, Any(), 0, alt, v, i, Ch.jump(t, pc, fp, alt, 0, acc, 0, at, Any(), 0, Any(), 0, v), ({==}, {==})),
    ((({==}, {==}), ({==}, {==}))), status(S.Cpu{U32.add(at, 1), alt, fp, 0, acc}, v, z0, k), g, rg)

# The lane behind the question 3
# ------------------------------

def alt.size(+top: Nat, b: Bool, +s: {Nm.fits(Nms.n32(), Sl.Slice.size(Nat.double(top))) == True{} : Bool}) -> {Nm.fits(Nms.n32(), Fr.Alt(0n, top, b)) == True{} : Bool}:
  match b:
    case True{}:
      Nm.fits.le(Nms.n32(), 64n, Sl.Slice.size(Nat.double(top)), {==}, s)
    case False{}:
      +m = Nat.mul(31n, Nat.double(top))
      Nm.fits.le(Nms.n32(), Nat.add(64n, top), Sl.Slice.size(Nat.double(top)), K.le.trans(Nat.add(64n, top), Nat.add(64n, Nat.add(Nat.double(top), m)), Nat.add(192n, Nat.add(64n, Nat.add(Nat.double(top), m))),
        K.le.trans(top, Nat.double(top), Nat.add(Nat.double(top), m), Ar.le.double(top), K.le.add(Nat.double(top), m)), K.le.right(192n, Nat.add(64n, Nat.add(Nat.double(top), m)))), s)

def alt.fits(+top: Nat, +b: Bool, +f: {Nm.fits(Nms.n30(), Sl.Slice.size(Nat.double(top))) == True{} : Bool}) -> {Nm.fits(Nms.n32(), Fr.Alt(0n, top, b)) == True{} : Bool}:
  alt.size(top, b, Nm.fits.more(Nms.n30(), 2n, Sl.Slice.size(Nat.double(top)), f))

def alt.some(+top: Nat, b: Bool, +f: {Nm.fits(Nms.n32(), Fr.Alt(0n, top, b)) == True{} : Bool}) -> {U32.is_eq(Gr.U(Fr.Alt(0n, top, b)), 0) == False{} : Bool}:
  match b f:
    case True{} f0:
      some.frame(63n, f0)
    case False{} f0:
      some.frame(Nat.add(63n, top), f0)

# the machine at the start, with the other frame
def There(+top: Nat, +b: Bool, +at: U32) -> S.Cpu:
  S.Cpu{U32.add(at, 1), Gr.U(Fr.Alt(0n, top, b)), Gr.U(Fr.Fp(0n, top, b)), 0, 4294967295}

def other(+top: Nat, b: Bool, +at: U32) -> {There(top, b, at) == S.Cpu{U32.add(at, 1), Gr.U(Fr.Fp(0n, top, Bool.not(b))), Gr.U(Fr.Alt(0n, top, Bool.not(b))), 0, 4294967295} : S.Cpu}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a turn from d, and then the lane stands at the start
def Came(+p: Dw.Part, +waits: Bool, +ev: I.Env, +st: I.St, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, e => Gc.And(Gc.And(Ps.Turn(p, waits, d, v, e, v), Ps.Bare.at(d, v)), Dp.Code.at(ev, 0n, Nil{}, st, e, v)))

def came(+p: Dw.Part, +waits: Bool, +i: Nat, +rest: List<&2, Cd.Instr>, +ei: {Dp.Turn.code(i) == Con{Back(), rest} : List<&2, Cd.Instr>}, +ev: I.Env, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, +f: Re.Fits(Dw.Part.two(p)), +z0: S.Control.is(v, 0, 0), +ga: Dw.Gate(p, d), +fs: {Nm.fits(Nms.n30(), Sl.Slice.size(Nat.double(I.Env.top(ev)))) == True{} : Bool}, +s: Gc.And(Lt.Stands(ev, st, v), I.Env.pe(ev, v)), +b: Bool, +pc: U32, +kc: U32,
  +k: Bb.Block(Dp.Turn.code(i), I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v, pc, kc), +c: {d == S.Cpu{pc, Gr.U(Fr.Fp(0n, I.Env.top(ev), b)), Gr.U(Fr.Alt(0n, I.Env.top(ev), b)), 0, 4294967295} : S.Cpu}, be: Begin(I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v), +rg: Dp.Regs(Dw.call.of(p), v)) -> Came(p, waits, ev, st, d, v):
  (+at, (+pl, (+k0, bl))) = be
  +top = I.Env.top(ev)
  +n = I.Env.n(I.Env.at(ev, Lk.Fn.turn()))
  +d0 = {S.Cpu{pc, Gr.U(Fr.Fp(0n, top, b)), Gr.U(Fr.Alt(0n, top, b)), 0, 4294967295} : S.Cpu}
  (There(top, b, at), ((%Equal.sym(S.Cpu, d, d0, c) : Gc.And(Ps.Turn(p, waits, _, v, There(top, b, at), v), Ps.Bare.at(_, v));
    jump(p, waits, n, rest, at, pc, Gr.U(Fr.Fp(0n, top, b)), Gr.U(Fr.Alt(0n, top, b)), 4294967295, kc, v, f, z0, pl, (%ei : Bb.Block(_, n, v, pc, kc); k), (%c : Dw.Gate(p, _); ga), alt.some(top, b, alt.fits(top, b, fs)), rg)),
    (Bool.not(b), (U32.add(at, 1), (k0, (s, (Unit{}, (bl, other(top, b, at)))))))))

def came.of(+p: Dw.Part, +waits: Bool, +i: Nat, +rest: List<&2, Cd.Instr>, +ei: {Dp.Turn.code(i) == Con{Back(), rest} : List<&2, Cd.Instr>}, +ev: I.Env, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, +f: Re.Fits(Dw.Part.two(p)), +ga: Dw.Gate(p, d), +s: Lt.Stands(ev, st, v), +pe: I.Env.pe(ev, v), +b: Bool, +pc: U32, +kc: U32,
  +k: Bb.Block(Dp.Turn.code(i), I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v, pc, kc), +c: {d == S.Cpu{pc, Gr.U(Fr.Fp(0n, I.Env.top(ev), b)), Gr.U(Fr.Alt(0n, I.Env.top(ev), b)), 0, 4294967295} : S.Cpu}, +be: Begin(I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v), s0: Lt.Stands(ev, st, v), +rg: Dp.Regs(Dw.call.of(p), v)) -> Came(p, waits, ev, st, d, v):
  ((_, +fs), ((+z0, _), _)) = s0
  came(p, waits, i, rest, ei, ev, st, d, v, f, z0, ga, fs, (s, pe), b, pc, kc, k, c, be, rg)

def came.at(+p: Dw.Part, +waits: Bool, +i: Nat, +rest: List<&2, Cd.Instr>, +ei: {Dp.Turn.code(i) == Con{Back(), rest} : List<&2, Cd.Instr>}, +ev: I.Env, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, +f: Re.Fits(Dw.Part.two(p)), +ga: Dw.Gate(p, d), x: Dp.Code.at(ev, i, Nil{}, st, d, v), +be: Begin(I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v), +rg: Dp.Regs(Dw.call.of(p), v)) -> Came(p, waits, ev, st, d, v):
  (+b, (+pc, (+kc, ((+s, +pe), (_, (k, +c)))))) = x
  came.of(p, waits, i, rest, ei, ev, st, d, v, f, ga, s, pe, b, pc, kc, k, c, be, s, rg)

def back.of(+p: Dw.Part, +waits: Bool, +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +g: Ss.T(Op.Next.is_good(f)), +ds: List<&2, Nat>, +l: La.Lane(), +wa: Nat, +us: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +pg: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +no: N.Scan.none(v, N.Prog.two(X.Fixed.g(z))), +h: Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v),
  +o: Gc.And(Dp.Room(z, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), l, wa, us, m, r, pg, new, old, v), Ow.Holds(La.own(l), Op.Next.tree(f), m, new, old, Gc.Regs.next(r))), q: Came(p, waits, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), I.St{m, Dl.Regs(r, us), pg}, d, v)) ->
  Hp.Ex(S.Cpu, e => Gc.And(Gc.And(Ps.Turn(p, waits, d, v, e, v), Ps.Bare.at(d, v)), Dp.Rests(z, f, 0n, e, v))):
  (+e, (t, c)) = q
  (e, (t, (g, (ds, (l, (wa, (us, (m, (r, (pg, (new, (old, ((c, (no, h)), o)))))))))))))

# LEMMA
def back(+p: Dw.Part, +waits: Bool, +i: Nat, +rest: List<&2, Cd.Instr>, +ei: {Dp.Turn.code(i) == Con{Back(), rest} : List<&2, Cd.Instr>}, +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +fi: Re.Fits(Dw.Part.two(p)), +ga: Dw.Gate(p, d), x: Dp.Rests(z, f, i, d, v), +rg: Dp.Regs(Dw.call.of(p), v)) -> Hp.Ex(S.Cpu, e => Gc.And(Gc.And(Ps.Turn(p, waits, d, v, e, v), Ps.Bare.at(d, v)), Dp.Rests(z, f, 0n, e, v))):
  match x:
    case Tuple{+g, Tuple{+ds, Tuple{+l, Tuple{+wa, Tuple{+us, Tuple{+m, Tuple{+r, Tuple{+pg, Tuple{+new, Tuple{+old, Tuple{Tuple{+c, Tuple{+no, +h}}, +o}}}}}}}}}}}:
      back.of(p, waits, z, f, d, v, g, ds, l, wa, us, m, r, pg, new, old, no, h, o, came.at(p, waits, i, rest, ei, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), I.St{m, Dl.Regs(r, us), pg}, d, v, fi, ga, c, begin(X.Fixed.g(z), X.Fixed.x(z), ds, v, h), rg))
