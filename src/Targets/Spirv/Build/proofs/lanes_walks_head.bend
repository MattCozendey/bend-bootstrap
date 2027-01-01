# What a turn sees after its head
# ===============================
#
# From the instruction at pc (Ins of ../../Machine/proofs/step.bend), LEMMA head: the variables after the head of the turn, but the two that its operands use. LEMMA looks: Looks of ./lanes_inside_ahead.bend, for an operation that is
# no jump with a frame, and for a goto that finds the flags of its frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as St
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_frame.bend as Le
import ./lanes_steps.bend as Ls
import ../../Machine/group.bend as G
import ./lanes_ticks.bend as Ti
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_ahead.bend as Ah

def Vs() -> Data:
  List<&2, U32>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# the variables after the head: the operation n, its operands, and those of the lane
def Head(+n: U32, +yl: U32, +yh: U32, +m: Mm.Buffers, e: R.End()) -> Data:
  Hp.Ex(Vs(), us => Gc.And({e == Some{Me.St{us, m}} : R.End()}, Gc.And({Me.At(U32, us, Ma.Code(), 0) == Some{n} : Maybe<&2, U32>}, Gc.And(S.Vars.has(us, Ma.YL(), yl), S.Vars.has(us, Ma.YHi(), yh)))))

def ends() -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End())))

def head.row(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +run: U32, +left: U32, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, i: St.Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2)) ->
  Head(n, y1, y2, m, R.Run(Ks.Turn.head(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  (+c, i1) = i
  (+a, i2) = i1
  (+b, i3) = i2
  (+p, i4) = i3
  (+q, i5) = i4
  (i6, i7) = i5
  (+h0, i8) = i6
  (+h1, i9) = i8
  (+h2, +h3) = i9
  (j0, j1) = i7
  (+k0, j2) = j0
  (+k1, j3) = j2
  (k2, k3) = j3
  (g0, g1) = j1
  F.fetch(e0 => Head(n, y1, y2, m, e0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), ends())), 0, 0, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, c, a, b, d1, e1, h0, h1, h2, h3, R.some(O.Right(c, 12n), e1, k1),
    O.x(e0 => Head(n, y1, y2, m, e0), p, Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), ends()), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, 0, fp, ok, u, w, fs, fe, fm, x1, x2, k2, g0, +u3 => +w3 =>
      O.y(e0 => Head(n, y1, y2, m, e0), q, ends(), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, yl, yh, rl, rh, 0, fp, ok, u3, w3, fs, fe, fm, y1, y2, k3, g1, +u4 => +w4 =>
        R.set(e0 => Head(n, y1, y2, m, e0), Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], m, n, R.some(U32.and(c, 255), n, k0),
          ([run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], ({==}, ({==}, ({==}, {==}))))))))

# LEMMA
def head(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +o1: U32, +o2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +vs: Vs(), +r: U32, +l: U32, +i: St.Ins(two, m, pc, fp, n, e1, d1, o1, o2, y1, y2), h: {T.Seen(Some{Me.St{vs, m}}) == Some{T.Kept{r, l, pc, fp, alt, sp, two, acc, m}} : Maybe<&2, T.Kept>}) ->
  Head(n, y1, y2, m, R.Run(Ks.Turn.head(), 0, 0, vs, m)):
  +k = {T.Kept{r, l, pc, fp, alt, sp, two, acc, m} : T.Kept}
  Ti.peel0(vs => Head(n, y1, y2, m, R.Run(Ks.Turn.head(), 0, 0, vs, m)), vs, m, k, h, +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 => +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 => +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 => +x24 => +x25 => +x26 => +x27 => +e => (
    +q = {K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, k, e) : {T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m} == k : T.Kept}};
    %Equal.sym(U32, x2, pc, Equal.cong(T.Kept, U32, k => Ti.Kept.pc(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, k, q)) : Head(n, y1, y2, m, R.Run(Ks.Turn.head(), 0, 0, [x0, x1, _, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m));
    %Equal.sym(U32, x4, fp, Equal.cong(T.Kept, U32, k => Ti.Kept.fp(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, k, q)) : Head(n, y1, y2, m, R.Run(Ks.Turn.head(), 0, 0, [x0, x1, pc, x3, _, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m));
    %Equal.sym(U32, x7, two, Equal.cong(T.Kept, U32, k => Ti.Kept.two(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, k, q)) : Head(n, y1, y2, m, R.Run(Ks.Turn.head(), 0, 0, [x0, x1, pc, x3, fp, x5, x6, _, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m));
    head.row(n, two, pc, fp, x5, x6, x8, e1, d1, o1, o2, y1, y2, m, x0, x1, x3, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, i)))

# What the turn looks at
# ----------------------

def K127(+n: U32) -> U32:
  U32.and(n, 127)

# the operation k is no jump, or a goto to an y that is no frame or whose flags are there; and it reads no array
def Sees(+k: U32, +yl: U32, +yh: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(No(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{}))), No(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})))),
    Gc.And(No(U32.is_eq(k, Ma.Op.number(Ma.Op.flat_get{}))), Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), Gt.Only(J.Jump.is_frame(yh), Le.Flags.read(v, yl)))))

def never(-d: Data, b: Bool, h: No(b)) -> Gt.Only(b, d):
  match b h:
    case True{} e:
      K.ft(d, e)
    case False{} _:
      Unit{}

def worth(+us: Vs(), +v: Mm.Buffers, +yl: U32, +hl: S.Vars.has(us, Ma.YL(), yl), h: Le.Flags.read(v, yl)) -> Mu.Worth(G.Flags(Ma.V(Ma.YL())), us, v):
  (+x, +e) = h
  (x, R.at(1, Ma.Add(Ma.Shr(Ma.V(Ma.YL()), 2), Ma.K(1)), us, v, U32.add(U32.shrn(yl, 2n), 1), x,
    R.bin(Sh.Bin.add{}, Ma.Shr(Ma.V(Ma.YL()), 2), Ma.K(1), us, v, U32.shrn(yl, 2n), 1, U32.add(U32.shrn(yl, 2n), 1), R.bin(Sh.Bin.shr{}, Ma.V(Ma.YL()), Ma.K(2), us, v, yl, 2, U32.shrn(yl, 2n), hl, {==}, Ls.shr(yl)), {==}, {==}), e))

def worths(b: Bool, +us: Vs(), +v: Mm.Buffers, +yl: U32, +hl: S.Vars.has(us, Ma.YL(), yl), h: Gt.Only(b, Le.Flags.read(v, yl))) -> Gt.Only(b, Mu.Worth(G.Flags(Ma.V(Ma.YL())), us, v)):
  match b h:
    case True{} x:
      worth(us, v, yl, hl, x)
    case False{} _:
      Unit{}

def goes(b: Bool, +us: Vs(), +v: Mm.Buffers, +yl: U32, +yh: U32, +hl: S.Vars.has(us, Ma.YL(), yl), +hh: S.Vars.has(us, Ma.YHi(), yh), h: Gt.Only(b, Gt.Only(J.Jump.is_frame(yh), Le.Flags.read(v, yl)))) -> Gt.Only(b, Mu.Framed(Ma.YL(), Ma.YHi(), us, v)):
  match b h:
    case True{} x:
      (yh, (hh, worths(J.Jump.is_frame(yh), us, v, yl, hl, x)))
    case False{} _:
      Unit{}

def seen(+k: U32, +us: Vs(), +v: Mm.Buffers, +yl: U32, +yh: U32, +ws: Vs(), +w: Mm.Buffers, +more: Vs(), +hl: S.Vars.has(us, Ma.YL(), yl), +hh: S.Vars.has(us, Ma.YHi(), yh), h: Sees(k, yl, yh, v)) -> Gc.And(Mu.Mid.frames(Gt.Mid{k, us, v, ws, w}), Ah.Seen(Gt.Mid{k, us, v, ws, w}, more)):
  match h:
    case ((n1, n2), (n3, g)):
      ((never(Mu.Framed(Ma.XL(), Ma.XHi(), us, v), U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})), n1), (never(Mu.Framed(Ma.YL(), Ma.YHi(), us, v), U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})), n2), goes(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), us, v, yl, yh, hl, hh, g))),
        never(Gc.Alt(Gt.Zero(Gt.Arrays.test(), Gt.Lane.vars(us, more), v), Gt.Zero(Ma.V(G.Me()), Gt.Lane.vars(us, more), v)), U32.is_eq(k, Ma.Op.number(Ma.Op.flat_get{})), n3))

def which(+us: Vs(), +v: Mm.Buffers, +n: U32, +k: U32, +hc: {Me.At(U32, us, Ma.Code(), 0) == Some{n} : Maybe<&2, U32>}, h: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), us, v, k)) -> {K127(n) == k : U32}:
  K.some.inj(U32, K127(n), k, (%hc : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{127}, b => Me.Bin.eval(Sh.Bin.and{}, a, b))) == Some{k} : Maybe<&2, U32>}; h))

def Got.vs(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

def Got.m(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, m}:
      m

def looks.at(+n: U32, +yl: U32, +yh: U32, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, hd: Head(n, yl, yh, v, R.Run(Ks.Turn.head(), 0, 0, vs, v)), +ok: Sees(K127(n), yl, yh, v), m: Gt.Mid, h: Gt.Mid.is(vs, v, m)) -> Ah.Looks(vs, more, v):
  match hd m h:
    case Tuple{+us2, Tuple{+r2, Tuple{+hc, Tuple{+hl, +hh}}}} Gt.Mid{+k, +us, +u, +ws, +w} Tuple{+r, Tuple{+ek, +rest}}:
      +q = {K.some.inj(Me.St, Me.St{us2, v}, Me.St{us, u}, Equal.trans(R.End(), Some{Me.St{us2, v}}, R.Run(Ks.Turn.head(), 0, 0, vs, v), Some{Me.St{us, u}}, Equal.sym(R.End(), R.Run(Ks.Turn.head(), 0, 0, vs, v), Some{Me.St{us2, v}}, r2), r)) : {Me.St{us2, v} == Me.St{us, u} : Me.St}}
      +e1 = {Equal.cong(Me.St, Vs(), s => Got.vs(s), Me.St{us2, v}, Me.St{us, u}, q) : {us2 == us : Vs()}}
      +e2 = {Equal.cong(Me.St, Mm.Buffers, s => Got.m(s), Me.St{us2, v}, Me.St{us, u}, q) : {v == u : Mm.Buffers}}
      +hc2 = {(%e1 : {Me.At(U32, _, Ma.Code(), 0) == Some{n} : Maybe<&2, U32>}; hc) : {Me.At(U32, us, Ma.Code(), 0) == Some{n} : Maybe<&2, U32>}}
      +hl2 = {(%e1 : S.Vars.has(_, Ma.YL(), yl); hl) : S.Vars.has(us, Ma.YL(), yl)}
      +hh2 = {(%e1 : S.Vars.has(_, Ma.YHi(), yh); hh) : S.Vars.has(us, Ma.YHi(), yh)}
      +ok2 = {(%which(us, u, n, k, hc2, ek) : Sees(_, yl, yh, u); (%e2 : Sees(K127(n), yl, yh, _); ok)) : Sees(k, yl, yh, u)}
      (Gt.Mid{k, us, u, ws, w}, ((r, (ek, rest)), seen(k, us, u, yl, yh, ws, w, more, hl2, hh2, ok2)))

def looks.by(+n: U32, +yl: U32, +yh: U32, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, hd: Head(n, yl, yh, v, R.Run(Ks.Turn.head(), 0, 0, vs, v)), +ok: Sees(K127(n), yl, yh, v), h: Sigma<&2, &2, Gt.Mid, m => Gt.Mid.is(vs, v, m)>) -> Ah.Looks(vs, more, v):
  (+m, +mi) = h
  looks.at(n, yl, yh, vs, more, v, hd, ok, m, mi)

# LEMMA
def looks(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +v: Mm.Buffers, +vs: Vs(), +more: Vs(), +s: Me.St, +i: St.Ins(two, v, pc, fp, n, e1, d1, x1, x2, y1, y2), ro: Ti.Row(vs, S.Cpu{pc, fp, alt, sp, acc}, two, v), run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}, +ok: Sees(K127(n), y1, y2, v)) -> Ah.Looks(vs, more, v):
  (+r, h1) = ro
  (+l, +h) = h1
  looks.by(n, y1, y2, vs, more, v, head(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, v, vs, r, l, i, h), ok, Gt.mid(vs, v, s, run))
