# A helper writes the arrays on the way
# =====================================
#
# UNFINISHED, never judged: the walk along the way is not here. For Flat.law of ./lanes_hops_law.bend, which is OPEN. Arrays of ./lanes_hops_more.bend names a step of the model that is before an instruction flat_set. The lane is beside it with the same code and the same operands, and no other side than a turn starts there. So the lane is before the same instruction, where a helper gives up (Gives.up of ./lanes_turns.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/step.bend as St
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_done_turn.bend as Dt
import ./lanes_follow.bend as F
import ./lanes_hops.bend as Ho
import ./lanes_hops_apart.bend as Ap
import ./lanes_hops_ends.bend as He
import ./lanes_hops_flat.bend as Fa
import ./lanes_hops_jump.bend as Hj
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_more.bend as Hm
import ./lanes_hops_off.bend as Of
import ./lanes_hops_part_track.bend as Pt
import ./lanes_hops_step.bend as Hq
import ./lanes_hops_turn.bend as Ht
import ./lanes_like.bend as L
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_walks_view.bend as Wv

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Vs() -> Data:
  List<&2, U32>

# The instruction on the lane
# ---------------------------

def word(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, +al: F.Alike(two, most, waits, m, v), +r: Yes(My.Reads(i)), +h: {Me.Read(m, 0, i) == Some{x} : Mu()}) -> {Me.Read(v, 0, i) == Some{x} : Mu()}:
  (+e, (+w, _)) = al
  Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(m, 0, i), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), L.word.is(two, F.Asked(v), waits, m, v, i, L.of.like(Sl.Slice.size(two), F.Asked(v), waits, m, v, w), e, Dt.some.in(m, 0, i, x, h), Of.off(i, F.Asked(v), waits, r))), h)

def slot(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +t32: U32, +i: U32, +l: U32, +h: U32, +al: F.Alike(two, most, waits, m, v), +r: Yes(My.Loads.in(t32, i)), t: O.Two(m, 0, i, l, h)) -> O.Two(v, 0, i, l, h):
  (a, b) = t
  (word(two, most, waits, m, v, i, l, al, K.and.l(My.Reads(i), My.Under(t32, i), K.and.l(My.Reads.in(t32, i), My.Reads.in(t32, U32.add(i, 1)), r)), a),
    word(two, most, waits, m, v, U32.add(i, 1), h, al, K.and.l(My.Reads(U32.add(i, 1)), My.Under(t32, U32.add(i, 1)), K.and.r(My.Reads.in(t32, i), My.Reads.in(t32, U32.add(i, 1)), r)), b))

def code.one(+m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : MB()}, h: {Me.Read(m, 3, i) == Some{x} : Mu()}) -> {Me.Read(v, 3, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(v, 3, i), Me.Read(m, 3, i), Some{x}, Lb.same3.read(m, v, i, e), h)

def codes(+m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +l: U32, +h: U32, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : MB()}, t: O.Two(m, 3, i, l, h)) -> O.Two(v, 3, i, l, h):
  (a, b) = t
  (code.one(m, v, i, l, e, a), code.one(m, v, U32.add(i, 1), h, e, b))

def arg(o: O.Mode, +t32: U32, +a: U32, +e: U32, +pc: U32, +fp: U32, +two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +l: U32, +h: U32, +al: F.Alike(two, most, waits, m, v), +l1: N.Longer(m, v, 1), +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : MB()}, x: O.Arg(o, t32, a, e, pc, fp, m, l, h)) -> O.Arg(o, t32, a, e, pc, fp, v, l, h):
  match o x:
    case O.Mode.local{} x0:
      (+i, t) = x0
      (i, slot(two, most, waits, m, v, t32, O.Left(U32.add(a, fp), 1n), l, h, al, i, t))
    case O.Mode.const{} x0:
      codes(m, v, U32.add(pc, a), l, h, e3, x0)
    case O.Mode.cell{+p} x0:
      (+i, (w, t)) = x0
      +j = O.Left(U32.add(fp, a), 1n)
      (i, (word(two, most, waits, m, v, j, p, al, K.and.l(My.Reads(j), My.Under(t32, j), i), w), He.long(m, v, l1, U32.add(O.Right(p, 2n), O.Left(e, 1n)), l, h, t)))
    case O.Mode.reg{} x0:
      (+i, t) = x0
      (i, slot(two, most, waits, m, v, t32, O.Left(U32.add(a, 0), 1n), l, h, al, i, t))

# LEMMA
def ins(+t32: U32, +zo: Ck.Rule, +two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +al: F.Alike(two, most, waits, m, v), +l1: N.Longer(m, v, 1), +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : MB()}, h: Mt.Ins(t32, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> St.Ins(t32, v, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, ((c0, (c1, (c2, c3))), (k, ((xa, _), (ya, _))))))))) = h
  (c, (a, (b, (p, (q, ((code.one(m, v, pc, c, e3, c0), (code.one(m, v, U32.add(pc, 1), a, e3, c1), (code.one(m, v, U32.add(pc, 2), b, e3, c2), code.one(m, v, U32.add(pc, 3), d, e3, c3)))),
    (k, (arg(p, t32, a, e, pc, fp, two, most, waits, m, v, xl, xh, al, l1, e3, xa), arg(q, t32, b, e, pc, fp, two, most, waits, m, v, yl, yh, al, l1, e3, ya)))))))))

# The head of the turn
# --------------------

# as Head of ./lanes_hops_jump.bend, with the first operand
def Head(+n: U32, +xl: U32, +m: Mm.Buffers, e: R.End()) -> Data:
  Hp.Ex(Vs(), us => Gc.And({e == Some{Me.St{us, m}} : R.End()}, Gc.And(S.Vars.has(us, Ma.Code(), n), S.Vars.has(us, Ma.XL(), xl))))

def head.row(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +run: U32, +left: U32, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, i: St.Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2)) ->
  Head(n, x1, m, R.Run(Ks.Turn.head(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  (+c, (+a, (+b, (+p, (+q, ((+h0, (+h1, (+h2, +h3))), ((+k0, (+k1, (k2, k3))), (g0, g1)))))))) = i
  Fe.fetch(e0 => Head(n, x1, m, e0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Hj.ends())), 0, 0, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, c, a, b, d1, e1, h0, h1, h2, h3, R.some(O.Right(c, 12n), e1, k1),
    O.x(e0 => Head(n, x1, m, e0), p, Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Hj.ends()), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, 0, fp, ok, u, w, fs, fe, fm, x1, x2, k2, g0, +u3 => +w3 =>
      O.y(e0 => Head(n, x1, m, e0), q, Hj.ends(), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, yl, yh, rl, rh, 0, fp, ok, u3, w3, fs, fe, fm, y1, y2, k3, g1, +u4 => +w4 =>
        R.set(e0 => Head(n, x1, m, e0), Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], m, n, R.some(U32.and(c, 255), n, k0),
          ([run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], ({==}, ({==}, {==})))))))

def Seen(+n: U32, +two: U32, +pc: U32, +fp: U32, +xl: U32, +m: Mm.Buffers, +vs: Vs()) -> Type:
  {Me.At(U32, vs, 2, 0) == Some{pc} : Mu()} -> {Me.At(U32, vs, 4, 0) == Some{fp} : Mu()} -> {Me.At(U32, vs, 7, 0) == Some{two} : Mu()} -> Head(n, xl, m, R.Run(Ks.Turn.head(), 0, 0, vs, m))

def head(+n: U32, +two: U32, +pc: U32, +fp: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +vs: Vs(), +i: St.Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2), +full: Gt.Full(vs), +hp: S.Vars.has(vs, Ma.Pc(), pc), +hf: S.Vars.has(vs, Ma.Fp(), fp), +ht: S.Vars.has(vs, Ma.Two(), two)) -> Head(n, x1, m, R.Run(Ks.Turn.head(), 0, 0, vs, m)):
  Wv.peel(28n, vs => Seen(n, two, pc, fp, x1, m, vs), vs, full, +z0 => +z1 => +z2 => +z3 => +z4 => +z5 => +z6 => +z7 => +z8 => +z9 => +z10 => +z11 => +z12 => +z13 => +z14 => +z15 => +z16 => +z17 => +z18 => +z19 => +z20 => +z21 => +z22 => +z23 => +z24 => +z25 => +z26 => +z27 => +a => +b => +c => (
    %Equal.sym(U32, z2, pc, K.some.inj(U32, z2, pc, a)) : Head(n, x1, m, R.Run(Ks.Turn.head(), 0, 0, [z0, z1, _, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27], m));
    %Equal.sym(U32, z4, fp, K.some.inj(U32, z4, fp, b)) : Head(n, x1, m, R.Run(Ks.Turn.head(), 0, 0, [z0, z1, pc, z3, _, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27], m));
    %Equal.sym(U32, z7, two, K.some.inj(U32, z7, two, c)) : Head(n, x1, m, R.Run(Ks.Turn.head(), 0, 0, [z0, z1, pc, z3, fp, z5, z6, _, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27], m));
    head.row(n, two, pc, fp, z5, z6, z8, e1, d1, x1, x2, y1, y2, m, z0, z1, z3, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, i)))(hp)(hf)(ht)

# a helper gives up there
def out(+xl: U32, +xs: Vs(), +v: Mm.Buffers, +c: S.Vars.has(xs, Ma.Code(), Ma.Op.number(Ma.Op.flat_set{})), +x: S.Vars.has(xs, Ma.XL(), xl)) -> Hp.Ex(U32, y => Gc.And(R.Is(N.Gives.out(), xs, v, y), {U32.is_ne(y, 0) == True{} : Bool})):
  +y = Me.Bit(U32.is_ge(xl, 64))
  +z = Me.Bit(U32.is_eq(xl, 8))
  (1, (R.bin(Sh.Bin.or{}, G.Op.is(Ma.Op.flat_set{}), Ma.And(G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)))), xs, v, 1, 0, 1,
    R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.flat_set{})), xs, v, Ma.Op.number(Ma.Op.flat_set{}), Ma.Op.number(Ma.Op.flat_set{}), 1, c, {==}, {==}),
    R.bin(Sh.Bin.and{}, G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8))), xs, v, 0, U32.or(y, z), 0,
      R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.flat_get{})), xs, v, Ma.Op.number(Ma.Op.flat_set{}), Ma.Op.number(Ma.Op.flat_get{}), 0, c, {==}, {==}),
      R.bin(Sh.Bin.or{}, Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)), xs, v, y, z, U32.or(y, z), R.bin(Sh.Bin.ge{}, Ma.X(), Ma.K(64), xs, v, xl, 64, y, x, {==}, {==}), R.bin(Sh.Bin.eq{}, Ma.X(), Ma.K(8), xs, v, xl, 8, z, x, {==}, {==}), {==}),
      Equal.cong(U32, Mu(), a => Some{a}, U32.and(0, U32.or(y, z)), 0, Wa.zero.and(U32.or(y, z)))), {==}), {==}))

def up.of(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +xs: Vs(), +e: {R.Run(Ks.Turn.head(), 0, 0, S.Cpu.vars(d, Gr.U(two)), v) == Some{Me.St{xs, v}} : R.End()}, g: Hp.Ex(U32, y => Gc.And(R.Is(N.Gives.out(), xs, v, y), {U32.is_ne(y, 0) == True{} : Bool}))) -> Tu.Gives.up(two, d, v):
  (+y, +o) = g
  (xs, (y, (e, o)))

def up.at(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +xl: U32, h: Head(Ma.Op.number(Ma.Op.flat_set{}), xl, v, R.Run(Ks.Turn.head(), 0, 0, S.Cpu.vars(d, Gr.U(two)), v))) -> Tu.Gives.up(two, d, v):
  (+xs, (+e, (+c, +x))) = h
  up.of(two, d, v, xs, e, out(xl, xs, v, c, x))
