# A helper writes the arrays on the way
# =====================================
#
# UNFINISHED, never judged: the walk along the way is not here. For Flat.law of ./lanes_hops_law.bend, which is OPEN. Arrays of ./lanes_hops_more.bend names a step of the model that is before an instruction flat_set. The lane is beside it with the same code and the same operands, and no other side than a turn starts there. So the lane is before the same instruction, where a helper gives up (Gives.up of ./lanes_turns.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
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
import ../../Machine/proofs/host/more.bend as Mo
import ./lanes_done_turn.bend as Dt
import ./lanes_follow.bend as F
import ./lanes_hops.bend as Ho
import ./lanes_hops_apart.bend as Ap
import ./lanes_hops_ends.bend as He
import ./lanes_hops_flat.bend as Fa
import ./lanes_hops_jump.bend as Hj
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_meet.bend as Hx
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

# Where the model writes the arrays
# ---------------------------------

# a step at which the lane sets the arrays runs: it is not over
def sets.over(c: Md.Cfg, +st: U32, se: Hm.Sets(c), o: F.Over(c, st)) -> Empty:
  match c se o:
    case Md.Cfg.on{+us, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+r1, _}, _}}}}}}}}}}} Tuple{+io, _}:
      K.ff(Empty, (%r1 : {F.Is.over(_) == True{} : Bool}; io))
    case Md.Cfg.end{_} se _:
      se
    case Md.Cfg.bad{} se _:
      se

# the word at a mark is 189
def mark.code(x: Mu(), y: Mu(), h: {Mk.Is.mark(x, y) == True{} : Bool}) -> {x == Some{189} : Mu()}:
  match x y:
    case Some{+a} Some{+k}:
      Equal.cong(U32, Mu(), z => Some{z}, a, 189, Q.eq.of(a, 189, K.and.l(U32.is_eq(a, 189), U32.is_eq(k, 1) || U32.is_eq(k, 2), h)))
    case Some{+a} None{}:
      K.ff({Some{a} == Some{189} : Mu()}, h)
    case None{} _:
      K.ff({None{} == Some{189} : Mu()}, h)

# the word 189 is no flat_set
def not.set(+x: U32, +a: {x == 189 : U32}, k: {U32.and(x, 255) == Ma.Op.number(Ma.Op.flat_set{}) : U32}) -> Empty:
  K.ff(Empty, Equal.cong(U32, Bool, z => U32.is_eq(z, Ma.Op.number(Ma.Op.flat_set{})), U32.and(189, 255), Ma.Op.number(Ma.Op.flat_set{}), (%a : {U32.and(_, 255) == Ma.Op.number(Ma.Op.flat_set{}) : U32}; k)))

def Fp(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{_, +fp, _, _, _}:
      fp

def FS() -> U32:
  Ma.Op.number(Ma.Op.flat_set{})

# the lane is at the instruction of the model, with the same registers
def ins.lane(+t32: U32, +zo: Ck.Rule, +two: Nat, +most: U32, +waits: Bool, +us: Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +fp: U32, +e: U32, +dd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, d: S.Cpu,
  fr: Tr.From(two, us, d), +al: F.Alike(two, most, waits, m, v), +tw: S.Vars.has(us, Ma.Two(), t32), +hp: S.Vars.has(us, Ma.Pc(), pc), +hf: S.Vars.has(us, Ma.Fp(), fp), mi: Mt.Ins(t32, zo, m, pc, fp, FS(), e, dd, xl, xh, yl, yh)) ->
    St.Ins(Gr.U(two), v, F.Cpu.pc(d), Fp(d), FS(), e, dd, xl, xh, yl, yh):
  match d fr:
    case S.Cpu{+pc2, +fp2, _, _, _} Tuple{_, Tuple{Tuple{+c1, Tuple{+c2, _}}, +t2}}:
      (_, (_, (_, (+l1, (_, (+e3, _)))))) = al
      +li = {ins(t32, zo, two, most, waits, m, v, pc, fp, FS(), e, dd, xl, xh, yl, yh, al, l1, e3, mi) : St.Ins(t32, v, pc, fp, FS(), e, dd, xl, xh, yl, yh)}
      %Ht.same(us, Ma.Two(), t32, Gr.U(two), tw, t2) : St.Ins(_, v, pc2, fp2, FS(), e, dd, xl, xh, yl, yh)
      %Ht.same(us, Ma.Pc(), pc, pc2, hp, c1) : St.Ins(t32, v, _, fp2, FS(), e, dd, xl, xh, yl, yh)
      %Ht.same(us, Ma.Fp(), fp, fp2, hf, c2) : St.Ins(t32, v, pc, _, FS(), e, dd, xl, xh, yl, yh)
      li

def gives.cpu(+two: Nat, d: S.Cpu, +v: Mm.Buffers, +e: U32, +dd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: St.Ins(Gr.U(two), v, F.Cpu.pc(d), Fp(d), FS(), e, dd, xl, xh, yl, yh)) -> Tu.Gives.up(two, d, v):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      up.at(two, S.Cpu{pc, fp, alt, sp, acc}, v, xl, head(FS(), Gr.U(two), pc, fp, e, dd, xl, xh, yl, yh, v, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), i, {==}, {==}, {==}, {==}))

# a helper gives up at the step at which the model sets the arrays
def gives.up.at(+two: Nat, +most: U32, +waits: Bool, c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, me: F.Meets(two, most, waits, c, d, v), se: Hm.Sets(c)) -> Tu.Gives.up(two, d, v):
  match c me se:
    case Md.Cfg.on{+us, +m, _, _} me0 se0:
      (+fr, +al) = me0
      (+zo, (+t32, (+pc, (+fp, (+e, (+dd, (+xl, (+xh, (+yl, (+yh, ((_, (+tw, (+hp, +hf))), +mi))))))))))) = se0
      gives.cpu(two, d, v, e, dd, xl, xh, yl, yh, ins.lane(t32, zo, two, most, waits, us, m, v, pc, fp, e, dd, xl, xh, yl, yh, d, fr, al, tw, hp, hf, mi))
    case Md.Cfg.end{_} me _:
      Empty.absurd(Tu.Gives.up(two, d, v), me)
    case Md.Cfg.bad{} me _:
      Empty.absurd(Tu.Gives.up(two, d, v), me)

# a turn that stays is at the word 189, and the model sets the arrays at no such word
def stays.cpu(+two: Nat, +most: U32, +waits: Bool, +us: Vs(), +m: Mm.Buffers, +v: Mm.Buffers, d: S.Cpu, +d1: S.Cpu, +t32: U32, +zo: Ck.Rule, +pc: U32, +fp: U32, +e: U32, +dd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, fr: Tr.From(two, us, d),
  al: F.Alike(two, most, waits, m, v), +hp: S.Vars.has(us, Ma.Pc(), pc), +mi: Mt.Ins(t32, zo, m, pc, fp, FS(), e, dd, xl, xh, yl, yh), st: F.Stays(v, d, d1)) -> Empty:
  match d fr al st:
    case S.Cpu{+pc2, +fp2, +al2, +sp2, +ac2} Tuple{_, Tuple{Tuple{+c1, _}, _}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e3, _}}}}}} st0:
      +rv = Ap.stays(v, S.Cpu{pc2, fp2, al2, sp2, ac2}, d1, st0)
      +rp = Equal.trans(Mu(), Me.Read(v, 3, pc), Me.Read(v, 3, pc2), Some{189}, Equal.cong(U32, Mu(), z => Me.Read(v, 3, z), pc, pc2, Ht.same(us, Ma.Pc(), pc, pc2, hp, c1)), rv)
      +rm = Equal.trans(Mu(), Me.Read(m, 3, pc), Me.Read(v, 3, pc), Some{189}, Equal.sym(Mu(), Me.Read(v, 3, pc), Me.Read(m, 3, pc), Lb.same3.read(m, v, pc, e3)), rp)
      K.ff(Empty, Equal.cong(U32, Bool, z => U32.is_eq(z, 189), FS(), 189, Ap.number(t32, zo, m, pc, fp, FS(), e, dd, xl, xh, yl, yh, rm, mi)))

def sets.stays(+two: Nat, +most: U32, +waits: Bool, c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, me: F.Meets(two, most, waits, c, d, v), se: Hm.Sets(c), st: F.Stays(v, d, d1)) -> Empty:
  match c me se:
    case Md.Cfg.on{+us, +m, _, _} me0 se0:
      (+fr, +al) = me0
      (+zo, (+t32, (+pc, (+fp, (+e, (+dd, (+xl, (+xh, (+yl, (+yh, ((_, (_, (+hp, _))), +mi))))))))))) = se0
      stays.cpu(two, most, waits, us, m, v, d, d1, t32, zo, pc, fp, e, dd, xl, xh, yl, yh, fr, al, hp, mi, st)
    case Md.Cfg.end{_} me _:
      me
    case Md.Cfg.bad{} me _:
      me

# The walk
# --------

# a turn of the Par is the turn that Hosted says
def Rest.par(rest: F.Sides(), +two: Nat, +most: U32, +last: Bool, +c: Md.Cfg, +d1: S.Cpu, +u: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  F.Par(rest, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w)

def par.one(rest: F.Sides(), +two: Nat, +most: U32, +last: Bool, +c: Md.Cfg, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +e1: S.Cpu, +y: Mm.Buffers, +gs: N.Halfs(), +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, o: Tr.One(d1, u, ks, e1, y, gs), pr: Rest.par(rest, two, most, last, c, d1, u, c2, d2, w)) ->
  Rest.par(rest, two, most, last, c, e1, y, c2, d2, w):
  (+o1, (+o2, _)) = o
  %o1 : Rest.par(rest, two, most, last, c, _, y, c2, d2, w)
  %o2 : Rest.par(rest, two, most, last, c, d1, _, c2, d2, w)
  pr

def par.ex(rest: F.Sides(), +two: Nat, +most: U32, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e1: S.Cpu, +y: Mm.Buffers, +gs: N.Halfs(), +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers,
  ex: Hp.Ex(N.Halfs(), ks => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks)), st: Tr.Step(Tr.Act.turn{}, two, d, v, e1, y, gs), pr: Rest.par(rest, two, most, last, c, d1, u, c2, d2, w)) -> Rest.par(rest, two, most, last, c, e1, y, c2, d2, w):
  (+ks, +sk) = ex
  par.one(rest, two, most, last, c, d1, u, ks, e1, y, gs, c2, d2, w, Tr.step.one(Tr.Act.turn{}, two, d, v, d1, u, ks, e1, y, gs, sk, st), pr)

# Before the n steps of the model one of them sets the arrays: then one turn of the lane is at a flat_set, and gives up there
def walk(ss: F.Sides(), i: Nat, +two: Nat, +most: U32, +waits: Bool, +hw: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, p: F.Par(ss, two, most, waits, last, c, d, v, c2, d2, w),
  lt: Gc.Lt(i, F.Model.steps(ss)), se: Hm.Sets(Mk.Steps(i, c, most)), ho: F.Hosted(F.Lane.acts(ss), hw, most, two, d, v)) -> Fa.Writes(F.Lane.acts(ss), two, d, v):
  match ss i p lt se ho:
    case Nil{} +k _ lt0 _ _:
      K.lt.zero(Fa.Writes(Nil{}, two, d, v), k, lt0)
    case Con{F.Side.turn{}, +rest} 0n p0 _ se0 ho0:
      (+me, _) = p0
      (+e1, (+y, (+gs, (+st, _)))) = ho0
      (e1, (y, (gs, (st, Inl{({==}, gives.up.at(two, most, waits, c, d, v, me, se0))}))))
    case Con{F.Side.turn{}, +rest} 1n+j p0 lt0 se0 ho0:
      (_, (+d1, (+u, (((+tb, _), _), +pr)))) = p0
      (+e1, (+y, (+gs, (+st, +hr)))) = ho0
      (e1, (y, (gs, (st, Inr{walk(rest, j, two, most, False{}, False{}, last, Mk.Step(c, most), e1, y, c2, d2, w, par.ex(rest, two, most, last, c, d, v, d1, u, e1, y, gs, c2, d2, w, Hx.turn.step(two, most, c, d, v, d1, u, tb), st, pr), lt0, se0, hr)}))))
    case Con{F.Side.bulk{+d1, +u}, +rest} 0n p0 _ se0 ho0:
      (+me, _) = p0
      (+sy, _) = ho0
      Empty.absurd(Fa.Writes(Con{Tr.Act.bulk{d1, u}, F.Lane.acts(rest)}, two, d, v), sets.stays(two, most, waits, c, d, v, d1, me, se0, sy))
    case Con{F.Side.bulk{+d1, +u}, +rest} 1n+j p0 lt0 se0 ho0:
      (_, ((+bb, _), +pr)) = p0
      (_, +hr) = ho0
      (d1, (u, (Nil{}, (Pt.bulk.step(two, most, c, d, v, d1, u, bb), Inr{walk(rest, j, two, most, False{}, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w, pr, lt0, se0, hr)}))))
    case Con{F.Side.front{+d1, +u}, +rest} 0n p0 _ se0 ho0:
      (+me, _) = p0
      (+sy, _) = ho0
      Empty.absurd(Fa.Writes(Con{Tr.Act.bulk{d1, u}, F.Lane.acts(rest)}, two, d, v), sets.stays(two, most, waits, c, d, v, d1, me, se0, sy))
    case Con{F.Side.front{+d1, +u}, +rest} 1n+j p0 lt0 se0 ho0:
      (_, ((+fb, _), +pr)) = p0
      (_, +hr) = ho0
      (d1, (u, (Nil{}, (Pt.front.step(two, most, c, d, v, d1, u, fb), Inr{walk(rest, j, two, most, False{}, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w, pr, lt0, se0, hr)}))))
    case Con{F.Side.end{}, +rest} 0n p0 _ se0 _:
      (_, ((+ov, _), _)) = p0
      Empty.absurd(Fa.Writes(F.Lane.acts(rest), two, d, v), sets.over(c, 0, se0, ov))
    case Con{F.Side.end{}, +rest} 1n+j p0 lt0 se0 ho0:
      (_, (_, +pr)) = p0
      walk(rest, j, two, most, waits, hw, last, Mk.Step(c, most), d, v, c2, d2, w, pr, lt0, se0, ho0)
    case Con{F.Side.ask{+u, +lots}, +rest} 0n p0 _ se0 _:
      (_, ((+ov, _), _)) = p0
      Empty.absurd(Fa.Writes(Con{Tr.Act.host{u}, F.Lane.acts(rest)}, two, d, v), sets.over(c, 4, se0, ov))
    case Con{F.Side.ask{+u, +lots}, +rest} 1n+j p0 lt0 se0 ho0:
      (_, (_, (((+bp, _), _), +pr))) = p0
      (+b, (_, +hr)) = ho0
      (d, (u, (Nil{}, ((({==}, ({==}, {==})), bp), Inr{walk(rest, j, two, most, True{}, b, last, Mk.Step(c, most), d, u, c2, d2, w, pr, lt0, se0, hr)}))))
    case Con{F.Side.rest{+u}, +rest} +k p0 lt0 se0 ho0:
      (_, (_, (+bp, +pr))) = p0
      (+b, (_, +hr)) = ho0
      (d, (u, (Nil{}, ((({==}, ({==}, {==})), bp), Inr{walk(rest, k, two, most, waits, b, last, c, d, u, c2, d2, w, pr, lt0, se0, hr)}))))

# The law
# -------

def Walked(+ev: I.Env, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers) -> Type:
  Hp.Ex(Nat, i => Gc.And(Gc.Lt(i, n), Hm.Sets(Mk.Steps(i, c, I.Env.most(ev))))) -> Fa.Writes(bs, Hq.Two(ev), d, v)

def walk.at(ss: F.Sides(), +ev: I.Env, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, p: F.Par(ss, Hq.Two(ev), I.Env.most(ev), False{}, last, c, d, v, c2, d2, w),
  ho: F.Hosted(F.Lane.acts(ss), False{}, I.Env.most(ev), Hq.Two(ev), d, v), ix: Hp.Ex(Nat, i => Gc.And(Gc.Lt(i, F.Model.steps(ss)), Hm.Sets(Mk.Steps(i, c, I.Env.most(ev)))))) -> Fa.Writes(F.Lane.acts(ss), Hq.Two(ev), d, v):
  (+i, (+lt, +se)) = ix
  walk(ss, i, Hq.Two(ev), I.Env.most(ev), False{}, False{}, last, c, d, v, c2, d2, w, p, lt, se, ho)

def joined.writes(ss: F.Sides(), +ev: I.Env, +last: Bool, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +ea: {F.Lane.acts(ss) == bs : Tr.Acts()}, +en: {F.Model.steps(ss) == n : Nat},
  p: F.Par(ss, Hq.Two(ev), I.Env.most(ev), False{}, last, c, d, v, Mk.Steps(n, c, I.Env.most(ev)), d2, w), ho: F.Hosted(bs, False{}, I.Env.most(ev), Hq.Two(ev), d, v)) -> Walked(ev, n, bs, c, d, v):
  %ea : Walked(ev, n, _, c, d, v)
  %en : Walked(ev, _, F.Lane.acts(ss), c, d, v)
  +ix => walk.at(ss, ev, last, c, d, v, Mk.Steps(n, c, I.Env.most(ev)), d2, w, p, (%Equal.sym(Tr.Acts(), F.Lane.acts(ss), bs, ea) : F.Hosted(_, False{}, I.Env.most(ev), Hq.Two(ev), d, v); ho), ix)

def joined.walked(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, jo: Hl.Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w)) -> Walked(ev, n, bs, c, d, v):
  (+ss, (+last, ((+ea, +en), (_, ((_, +p), +ho))))) = jo
  joined.writes(ss, ev, last, n, bs, c, d, v, d2, w, ea, en, p, ho)

def flat.rest(+ev: I.Env, +x: Ho.Spot, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +m: List<&2, Nt.Wd>, wk: Walked(ev, n, bs, c, d, v),
  ar: Gc.Alt({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(I.St.ws(Ho.Spot.st(x)), Nt.Flat.at()) : Nt.Wd}, Hp.Ex(Nat, i => Gc.And(Gc.Lt(i, n), Hm.Sets(Mk.Steps(i, c, I.Env.most(ev))))))) ->
  Gc.Alt({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(I.St.ws(Ho.Spot.st(x)), Nt.Flat.at()) : Nt.Wd}, Fa.Writes(bs, Hq.Two(ev), d, v)):
  match ar:
    case Inl{+s}:
      Inl{s}
    case Inr{+ix}:
      Inr{wk(ix)}

def flat.stop(+k: Nat, a: Wk.Aim, +ev: I.Env, +x: Ho.Spot, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers,
  +fi: {False{} == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, wk: Walked(ev, n, bs, c, d, v), ar: Hm.Arrays(a, ev, Ho.Spot.st(x), n, c)) -> Fa.Flat(1n+k, a, Ho.Spot.st(x), bs, Hq.Two(ev), d, v):
  match a ar:
    case Wk.Aim.stop{P.Stop{+s1, +s2, +s3, Nt.State{+m, +m1, +m2, +m3, +m4}}} ar0:
      match ar0:
        case Inl{+h}:
          K.ff(Fa.Flat(1n+k, Wk.Aim.stop{P.Stop{s1, s2, s3, Nt.State{m, m1, m2, m3, m4}}}, Ho.Spot.st(x), bs, Hq.Two(ev), d, v), Equal.trans(Bool, False{}, Lr.Nums.has_host(I.Env.n(ev)), True{}, fi, h))
        case Inr{+r}:
          flat.rest(ev, x, n, bs, c, d, v, m, wk, r)
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

def flat(l: Nat, +a: Wk.Aim, +ev: I.Env, +x: Ho.Spot, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers,
  fi: {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, wk: Walked(ev, n, bs, c, d, v), +ar: Hm.Arrays(a, ev, Ho.Spot.st(x), n, c)) -> Fa.Flat(l, a, Ho.Spot.st(x), bs, Hq.Two(ev), d, v):
  match l fi:
    case 0n _:
      Unit{}
    case 1n+(+k) fi0:
      flat.stop(k, a, ev, x, n, bs, c, d, v, fi0, wk, ar)

def flat.law() -> Hl.Flat.law():
  +l => +ev => +q => +ak => +a => +x => +b => +n => +bs => +c => +d => +v => +d2 => +w => +fi => +jo => +inv => +ar =>
    flat(l, a, ev, x, n, bs, c, d, v, fi, joined.walked(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w, jo), ar)
