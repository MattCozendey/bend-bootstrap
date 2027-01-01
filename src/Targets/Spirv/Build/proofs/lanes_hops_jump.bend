# The jump of a hop of Native
# ===========================
#
# Jump of ./lanes_hops.bend is a turn that runs an instruction How.ins of ../../Link/proofs/ruled_ins_step.bend. LEMMA jump: a jump to a function by its number is no return from a collection; of a goto by a word w, Back is that of its operation and of the
# high half of w (Goes).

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
import ../../Machine/proofs/step.bend as St
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/u32.bend as U32p
import ../../Code/impl.bend as Cd
import ../../Build/group.bend as Bg
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/jump_marks.bend as Jm
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Shader/proofs/code.bend as C
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_walks_view.bend as Wv
import ../../Machine/proofs/host/more.bend as Mo
import ./lanes_hops.bend as Ho
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_hops_kind.bend as Hk

def Vs() -> Data:
  List<&2, U32>

def Opt() -> Data:
  Maybe<&2, U32>

# The variables after the head
# ----------------------------

# n: the operation. xh: the high half of its first operand
def Head(+n: U32, +xh: U32, +m: Mm.Buffers, e: R.End()) -> Data:
  Hp.Ex(Vs(), us => Gc.And({e == Some{Me.St{us, m}} : R.End()}, Gc.And(S.Vars.has(us, Ma.Code(), n), S.Vars.has(us, Ma.XHi(), xh))))

def ends() -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End())))

def head.row(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +run: U32, +left: U32, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, i: St.Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2)) ->
  Head(n, x2, m, R.Run(Ks.Turn.head(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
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
  F.fetch(e0 => Head(n, x2, m, e0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), ends())), 0, 0, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, c, a, b, d1, e1, h0, h1, h2, h3, R.some(O.Right(c, 12n), e1, k1),
    O.x(e0 => Head(n, x2, m, e0), p, Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), ends()), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, 0, fp, ok, u, w, fs, fe, fm, x1, x2, k2, g0, +u3 => +w3 =>
      O.y(e0 => Head(n, x2, m, e0), q, ends(), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, yl, yh, rl, rh, 0, fp, ok, u3, w3, fs, fe, fm, y1, y2, k3, g1, +u4 => +w4 =>
        R.set(e0 => Head(n, x2, m, e0), Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], m, n, R.some(U32.and(c, 255), n, k0),
          ([run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], ({==}, ({==}, {==})))))))

def Seen(+n: U32, +two: U32, +pc: U32, +fp: U32, +xh: U32, +m: Mm.Buffers, +vs: Vs()) -> Type:
  {Me.At(U32, vs, 2, 0) == Some{pc} : Opt()} -> {Me.At(U32, vs, 4, 0) == Some{fp} : Opt()} -> {Me.At(U32, vs, 7, 0) == Some{two} : Opt()} -> Head(n, xh, m, R.Run(Ks.Turn.head(), 0, 0, vs, m))

def head(+n: U32, +two: U32, +pc: U32, +fp: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +vs: Vs(), +i: St.Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2), +full: Gt.Full(vs), +hp: S.Vars.has(vs, Ma.Pc(), pc), +hf: S.Vars.has(vs, Ma.Fp(), fp), +ht: S.Vars.has(vs, Ma.Two(), two)) -> Head(n, x2, m, R.Run(Ks.Turn.head(), 0, 0, vs, m)):
  Wv.peel(28n, vs => Seen(n, two, pc, fp, x2, m, vs), vs, full, +z0 => +z1 => +z2 => +z3 => +z4 => +z5 => +z6 => +z7 => +z8 => +z9 => +z10 => +z11 => +z12 => +z13 => +z14 => +z15 => +z16 => +z17 => +z18 => +z19 => +z20 => +z21 => +z22 => +z23 => +z24 => +z25 => +z26 => +z27 => +a => +b => +c => (
    %Equal.sym(U32, z2, pc, K.some.inj(U32, z2, pc, a)) : Head(n, x2, m, R.Run(Ks.Turn.head(), 0, 0, [z0, z1, _, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27], m));
    %Equal.sym(U32, z4, fp, K.some.inj(U32, z4, fp, b)) : Head(n, x2, m, R.Run(Ks.Turn.head(), 0, 0, [z0, z1, pc, z3, _, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27], m));
    %Equal.sym(U32, z7, two, K.some.inj(U32, z7, two, c)) : Head(n, x2, m, R.Run(Ks.Turn.head(), 0, 0, [z0, z1, pc, z3, fp, z5, z6, _, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27], m));
    head.row(n, two, pc, fp, z5, z6, z8, e1, d1, x1, x2, y1, y2, m, z0, z1, z3, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, i)))(hp)(hf)(ht)

# the instruction, without what it may read
def ins(+two: U32, +zo: Ck.Rule, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, i: Mt.Ins(two, zo, m, pc, fp, n, e, d, x1, x2, y1, y2)) -> St.Ins(two, m, pc, fp, n, e, d, x1, x2, y1, y2):
  match i:
    case Tuple{+c, Tuple{+a, Tuple{+b, Tuple{+p, Tuple{+q, Tuple{+f, Tuple{+g, Tuple{Tuple{+x, _}, Tuple{+y, _}}}}}}}}}:
      (c, (a, (b, (p, (q, (f, (g, (x, y))))))))

# The variables behind the turn
# -----------------------------

# a goto with a value leaves the high half, also at the end of the turn: that is no operation on floats
def high.end(+k: U32, +zs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, w, k), +l6: {U32.is_lt(k, 6) == False{} : Bool}, +l71: {U32.is_lt(k, 71) == True{} : Bool}, +q: {R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, w) == Some{Me.St{ws, u}} : R.End()}) -> {Me.At(U32, ws, Ma.XHi(), 0) == Me.At(U32, zs, Ma.XHi(), 0) : Opt()}:
  +g = {R.if.yes(o => {o == R.Run(Ma.Given(), 0, 0, zs, w) : R.End()}, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, zs, w, 1,
    R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71), zs, w, k, 71, 1, a, {==}, (%Equal.sym(Bool, U32.is_lt(k, 71), True{}, l71) : {Some{Me.Bit(_)} == Some{1} : Opt()}; {==})), {==}, {==}) : {R.Run(Hk.Gives(), 0, 0, zs, w) == R.Run(Ma.Given(), 0, 0, zs, w) : R.End()}}
  C.ran({Me.At(U32, ws, Ma.XHi(), 0) == Me.At(U32, zs, Ma.XHi(), 0) : Opt()}, R.Run(Ma.Given(), 0, 0, zs, w), as => b => R.Run(Ks.Turn.tail(), 0, 0, as, b), Me.St{ws, u}, (%g : {R.Then(_, Ks.Turn.tail(), 0, 0) == Some{Me.St{ws, u}} : R.End()}; (%Ts.tested.no(zs, w, k, a, l6) : {_ == Some{Me.St{ws, u}} : R.End()}; q)),
    +as => +b => +p => +r => Equal.trans(Opt(), Me.At(U32, ws, Ma.XHi(), 0), Me.At(U32, as, Ma.XHi(), 0), Me.At(U32, zs, Ma.XHi(), 0), Ts.stays(Ks.Turn.tail(), 0, 0, Ma.XHi(), as, b, Me.St{ws, u}, {==}, r), Ts.stays(Ma.Given(), 0, 0, Ma.XHi(), zs, w, Me.St{as, b}, {==}, p)))

def high.at(+k: U32, +ek: {U32.and(66, 127) == k : U32}, +body: Sh.Code, +xs: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +hc: S.Vars.has(xs, Ma.Code(), 66), +ks: Ts.Yes(Ts.Code.keeps(body, Ma.XHi())), +kc: Ts.Yes(Ts.Code.keeps(body, Ma.Code())), +l6: {U32.is_lt(k, 6) == False{} : Bool}, +l71: {U32.is_lt(k, 71) == True{} : Bool}, +e: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y) == R.Run(body, k, k, xs, y) : R.End()}, +run: {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == Some{Me.St{ws, u}} : R.End()}) -> {Me.At(U32, ws, Ma.XHi(), 0) == Me.At(U32, xs, Ma.XHi(), 0) : Opt()}:
  +s = {R.switch(o => {o == R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0) : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail()), 0, 0, xs, y, k, Hk.code.low(xs, y, 66, k, hc, ek), {==}) : {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0) : R.End()}}
  C.ran({Me.At(U32, ws, Ma.XHi(), 0) == Me.At(U32, xs, Ma.XHi(), 0) : Opt()}, R.Run(body, k, k, xs, y), zs => w => R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, w), Me.St{ws, u}, (%e : {R.Then(_, Ma.Tested(Ks.Turn.tail()), 0, 0) == Some{Me.St{ws, u}} : R.End()}; (%s : {_ == Some{Me.St{ws, u}} : R.End()}; run)),
    +zs => +w => +p => +q => Equal.trans(Opt(), Me.At(U32, ws, Ma.XHi(), 0), Me.At(U32, zs, Ma.XHi(), 0), Me.At(U32, xs, Ma.XHi(), 0), high.end(k, zs, w, ws, u, Hk.code.low(zs, w, 66, k, Equal.trans(Opt(), Me.At(U32, zs, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Some{66}, Ts.stays(body, k, k, Ma.Code(), xs, y, Me.St{zs, w}, kc, p), hc), ek), l6, l71, q), Ts.stays(body, k, k, Ma.XHi(), xs, y, Me.St{zs, w}, ks, p)))

# the operation, and when it is a goto with a value, the high half too
def Has(+n: U32, +xh: U32, +ws: Vs()) -> Data:
  Gc.And(S.Vars.has(ws, Ma.Code(), n), Gt.Only(U32.is_eq(n, 66), S.Vars.has(ws, Ma.XHi(), xh)))

def high(b: Bool, +n: U32, +xh: U32, +xs: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +e: {U32.is_eq(n, 66) == b : Bool}, +hc: S.Vars.has(xs, Ma.Code(), n), +hx: S.Vars.has(xs, Ma.XHi(), xh), +run: {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == Some{Me.St{ws, u}} : R.End()}) -> Gt.Only(b, S.Vars.has(ws, Ma.XHi(), xh)):
  match b:
    case True{}:
      Equal.trans(Opt(), Me.At(U32, ws, Ma.XHi(), 0), Me.At(U32, xs, Ma.XHi(), 0), Some{xh}, high.at(66, {==}, Ma.Goto(Ma.K(1)), xs, y, ws, u, (%U32p.u32.eq(n, 66, e) : S.Vars.has(xs, Ma.Code(), _); hc), {==}, {==}, {==}, {==}, {==}, run), hx)
    case False{}:
      Unit{}

def behind.at(+n: U32, +xh: U32, +m: Mm.Buffers, +us: Vs(), +ws: Vs(), +m2: Mm.Buffers, +run: {R.Run(Ma.Turn(), 0, 0, us, m) == Some{Me.St{ws, m2}} : R.End()}, h: Head(n, xh, m, R.Run(Ks.Turn.head(), 0, 0, us, m))) -> Has(n, xh, ws):
  match h:
    case Tuple{+xs, Tuple{+e, Tuple{+hc, +hx}}}:
      +q = {(%e : {R.Then(_, Ks.Turn.sw(), 0, 0) == Some{Me.St{ws, m2}} : R.End()}; (%Ts.turn.split(us, m) : {_ == Some{Me.St{ws, m2}} : R.End()}; run)) : {R.Run(Ks.Turn.sw(), 0, 0, xs, m) == Some{Me.St{ws, m2}} : R.End()}}
      (Equal.trans(Opt(), Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Some{n}, Ts.stays(Ks.Turn.sw(), 0, 0, Ma.Code(), xs, m, Me.St{ws, m2}, {==}, q), hc), high(U32.is_eq(n, 66), n, xh, xs, m, ws, m2, {==}, hc, hx, q))

# What Back is
# ------------

def Goes(+n: U32, +xh: U32) -> U32:
  U32.and(Me.Bit(U32.is_eq(n, 66)), Me.Bit(U32.is_eq(xh, 1920)))

def back.of(+n: U32, +xh: U32, +ws: Vs(), +u: Mm.Buffers, +hc: S.Vars.has(ws, Ma.Code(), n), +hx: S.Vars.has(ws, Ma.XHi(), xh)) -> R.Is(N.Back(), ws, u, Goes(n, xh)):
  R.bin(Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), Ma.K(1920)), ws, u, Me.Bit(U32.is_eq(n, 66)), Me.Bit(U32.is_eq(xh, 1920)), Goes(n, xh), R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(66), ws, u, n, 66, Me.Bit(U32.is_eq(n, 66)), hc, {==}, {==}), R.bin(Sh.Bin.eq{}, Ma.XH(), Ma.K(1920), ws, u, xh, 1920, Me.Bit(U32.is_eq(xh, 1920)), hx, {==}, {==}), {==})

def not.goto(b: Bool, +n: U32, +e: {U32.is_eq(n, 66) == b : Bool}, +h: {Bool.not(Qr.Hop.goto(n)) == True{} : Bool}) -> {U32.is_eq(n, 66) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      K.ff({U32.is_eq(n, 66) == False{} : Bool}, (%U32p.u32.eq(n, 66, e) : {Bool.not(Qr.Hop.goto(_)) == True{} : Bool}; h))

def No(+o: Ma.Op) -> Data:
  {U32.is_eq(Ma.Op.number(o), 66) == False{} : Bool}

def small.at(b: Bool, +x: U32, +e: {U32.is_eq(x, 66) == b : Bool}, +h: {U32.is_lt(U32.sub(x, 62), 3) == True{} : Bool}) -> {U32.is_eq(x, 66) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      K.ff({U32.is_eq(x, 66) == False{} : Bool}, (%U32p.u32.eq(x, 66, e) : {U32.is_lt(U32.sub(_, 62), 3) == True{} : Bool}; h))

def small.of(+o: Ma.Op, +p: Ma.Op, all: @+z: Bool -> {Bg.Op.mark(o, z) == o : Ma.Op}, +h: {Isq.How.jumps(o) == True{} : Bool}, s: Jm.Same(o, p)) -> No(p):
  match s:
    case Tuple{+z, +e}:
      %Equal.sym(Ma.Op, p, o, Equal.trans(Ma.Op, p, Bg.Op.mark(o, z), o, e, all(z))) : No(_)
      small.at(U32.is_eq(Ma.Op.number(o), 66), Ma.Op.number(o), {==}, h)

def small(+n: Re.Nums, +f: Cd.Word32, +o: Ma.Op, +e: {Bg.Op.mark(o, False{}) == o : Ma.Op}, all: @+z: Bool -> {Bg.Op.mark(o, z) == o : Ma.Op}, +h: {Isq.How.jumps(o) == True{} : Bool}) -> No(Re.Op.here(n, o, f)):
  small.of(o, Re.Op.here(n, o, f), all, h, Jm.either(f, n, o, e))

# a jump by the number of a function
def jumps(o: Ma.Op, +n: Re.Nums, +f: Cd.Word32, +h: {Isq.How.jumps(o) == True{} : Bool}) -> No(Re.Op.here(n, o, f)):
  match o:
    case Ma.Op.flo{+p}:
      small(n, f, Ma.Op.flo{p}, {==}, +z => {==}, h)
    case Ma.Op.eq{}:
      K.ff(No(Re.Op.here(n, Ma.Op.eq{}, f)), h)
    case Ma.Op.lt{}:
      K.ff(No(Re.Op.here(n, Ma.Op.lt{}, f)), h)
    case Ma.Op.kind{}:
      K.ff(No(Re.Op.here(n, Ma.Op.kind{}, f)), h)
    case Ma.Op.high{}:
      K.ff(No(Re.Op.here(n, Ma.Op.high{}, f)), h)
    case Ma.Op.low{}:
      K.ff(No(Re.Op.here(n, Ma.Op.low{}, f)), h)
    case Ma.Op.near{}:
      K.ff(No(Re.Op.here(n, Ma.Op.near{}, f)), h)
    case Ma.Op.no{+p}:
      small(n, f, Ma.Op.no{p}, {==}, +z => {==}, h)
    case Ma.Op.move{}:
      K.ff(No(Re.Op.here(n, Ma.Op.move{}, f)), h)
    case Ma.Op.add{}:
      K.ff(No(Re.Op.here(n, Ma.Op.add{}, f)), h)
    case Ma.Op.sub{}:
      K.ff(No(Re.Op.here(n, Ma.Op.sub{}, f)), h)
    case Ma.Op.mul{}:
      K.ff(No(Re.Op.here(n, Ma.Op.mul{}, f)), h)
    case Ma.Op.div{}:
      K.ff(No(Re.Op.here(n, Ma.Op.div{}, f)), h)
    case Ma.Op.mod{}:
      K.ff(No(Re.Op.here(n, Ma.Op.mod{}, f)), h)
    case Ma.Op.and{}:
      K.ff(No(Re.Op.here(n, Ma.Op.and{}, f)), h)
    case Ma.Op.or{}:
      K.ff(No(Re.Op.here(n, Ma.Op.or{}, f)), h)
    case Ma.Op.xor{}:
      K.ff(No(Re.Op.here(n, Ma.Op.xor{}, f)), h)
    case Ma.Op.shl{}:
      K.ff(No(Re.Op.here(n, Ma.Op.shl{}, f)), h)
    case Ma.Op.shr{}:
      K.ff(No(Re.Op.here(n, Ma.Op.shr{}, f)), h)
    case Ma.Op.ones{}:
      K.ff(No(Re.Op.here(n, Ma.Op.ones{}, f)), h)
    case Ma.Op.zeros{}:
      K.ff(No(Re.Op.here(n, Ma.Op.zeros{}, f)), h)
    case Ma.Op.log{}:
      K.ff(No(Re.Op.here(n, Ma.Op.log{}, f)), h)
    case Ma.Op.nat_add{}:
      K.ff(No(Re.Op.here(n, Ma.Op.nat_add{}, f)), h)
    case Ma.Op.nat_mul{}:
      K.ff(No(Re.Op.here(n, Ma.Op.nat_mul{}, f)), h)
    case Ma.Op.nat_sub{}:
      K.ff(No(Re.Op.here(n, Ma.Op.nat_sub{}, f)), h)
    case Ma.Op.tag{}:
      K.ff(No(Re.Op.here(n, Ma.Op.tag{}, f)), h)
    case Ma.Op.half{}:
      K.ff(No(Re.Op.here(n, Ma.Op.half{}, f)), h)
    case Ma.Op.with_low{}:
      K.ff(No(Re.Op.here(n, Ma.Op.with_low{}, f)), h)
    case Ma.Op.slot{}:
      K.ff(No(Re.Op.here(n, Ma.Op.slot{}, f)), h)
    case Ma.Op.plus{}:
      K.ff(No(Re.Op.here(n, Ma.Op.plus{}, f)), h)
    case Ma.Op.minus{}:
      K.ff(No(Re.Op.here(n, Ma.Op.minus{}, f)), h)
    case Ma.Op.span{}:
      K.ff(No(Re.Op.here(n, Ma.Op.span{}, f)), h)
    case Ma.Op.at{}:
      K.ff(No(Re.Op.here(n, Ma.Op.at{}, f)), h)
    case Ma.Op.words{}:
      K.ff(No(Re.Op.here(n, Ma.Op.words{}, f)), h)
    case Ma.Op.keep{}:
      K.ff(No(Re.Op.here(n, Ma.Op.keep{}, f)), h)
    case Ma.Op.own{}:
      K.ff(No(Re.Op.here(n, Ma.Op.own{}, f)), h)
    case Ma.Op.cons{}:
      K.ff(No(Re.Op.here(n, Ma.Op.cons{}, f)), h)
    case Ma.Op.snoc{}:
      K.ff(No(Re.Op.here(n, Ma.Op.snoc{}, f)), h)
    case Ma.Op.bool{}:
      K.ff(No(Re.Op.here(n, Ma.Op.bool{}, f)), h)
    case Ma.Op.label{}:
      K.ff(No(Re.Op.here(n, Ma.Op.label{}, f)), h)
    case Ma.Op.build{}:
      K.ff(No(Re.Op.here(n, Ma.Op.build{}, f)), h)
    case Ma.Op.odd{}:
      K.ff(No(Re.Op.here(n, Ma.Op.odd{}, f)), h)
    case Ma.Op.size{}:
      K.ff(No(Re.Op.here(n, Ma.Op.size{}, f)), h)
    case Ma.Op.load{}:
      K.ff(No(Re.Op.here(n, Ma.Op.load{}, f)), h)
    case Ma.Op.byte{}:
      K.ff(No(Re.Op.here(n, Ma.Op.byte{}, f)), h)
    case Ma.Op.flat_get{}:
      K.ff(No(Re.Op.here(n, Ma.Op.flat_get{}, f)), h)
    case Ma.Op.left{}:
      K.ff(No(Re.Op.here(n, Ma.Op.left{}, f)), h)
    case Ma.Op.right{}:
      K.ff(No(Re.Op.here(n, Ma.Op.right{}, f)), h)
    case Ma.Op.from{}:
      K.ff(No(Re.Op.here(n, Ma.Op.from{}, f)), h)
    case Ma.Op.count{}:
      K.ff(No(Re.Op.here(n, Ma.Op.count{}, f)), h)
    case Ma.Op.arr{}:
      K.ff(No(Re.Op.here(n, Ma.Op.arr{}, f)), h)
    case Ma.Op.new{}:
      K.ff(No(Re.Op.here(n, Ma.Op.new{}, f)), h)
    case Ma.Op.move_two{}:
      K.ff(No(Re.Op.here(n, Ma.Op.move_two{}, f)), h)
    case Ma.Op.arg{}:
      K.ff(No(Re.Op.here(n, Ma.Op.arg{}, f)), h)
    case Ma.Op.arg_two{}:
      K.ff(No(Re.Op.here(n, Ma.Op.arg_two{}, f)), h)
    case Ma.Op.call_arg{}:
      K.ff(No(Re.Op.here(n, Ma.Op.call_arg{}, f)), h)
    case Ma.Op.call_arg_two{}:
      K.ff(No(Re.Op.here(n, Ma.Op.call_arg_two{}, f)), h)
    case Ma.Op.store{}:
      K.ff(No(Re.Op.here(n, Ma.Op.store{}, f)), h)
    case Ma.Op.put{}:
      K.ff(No(Re.Op.here(n, Ma.Op.put{}, f)), h)
    case Ma.Op.flat_set{}:
      K.ff(No(Re.Op.here(n, Ma.Op.flat_set{}, f)), h)
    case Ma.Op.set{}:
      K.ff(No(Re.Op.here(n, Ma.Op.set{}, f)), h)
    case Ma.Op.cell{}:
      K.ff(No(Re.Op.here(n, Ma.Op.cell{}, f)), h)
    case Ma.Op.cell_two{}:
      K.ff(No(Re.Op.here(n, Ma.Op.cell_two{}, f)), h)
    case Ma.Op.go{}:
      K.ff(No(Re.Op.here(n, Ma.Op.go{}, f)), h)
    case Ma.Op.jump{}:
      not.goto(U32.is_eq(Ma.Op.number(Re.Op.here(n, Ma.Op.jump{}, f)), 66), Ma.Op.number(Re.Op.here(n, Ma.Op.jump{}, f)), {==}, Isq.nogo.jump(n, f))
    case Ma.Op.jump_one{}:
      not.goto(U32.is_eq(Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), 66), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), {==}, Isq.nogo.jump_one(n, f))
    case Ma.Op.jump_two{}:
      not.goto(U32.is_eq(Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f)), 66), Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f)), {==}, Isq.nogo.jump_two(n, f))
    case Ma.Op.goto{}:
      K.ff(No(Re.Op.here(n, Ma.Op.goto{}, f)), h)
    case Ma.Op.goto_one{}:
      K.ff(No(Re.Op.here(n, Ma.Op.goto_one{}, f)), h)
    case Ma.Op.call{}:
      K.ff(No(Re.Op.here(n, Ma.Op.call{}, f)), h)
    case Ma.Op.call_one{}:
      K.ff(No(Re.Op.here(n, Ma.Op.call_one{}, f)), h)
    case Ma.Op.return{}:
      K.ff(No(Re.Op.here(n, Ma.Op.return{}, f)), h)
    case Ma.Op.host{}:
      K.ff(No(Re.Op.here(n, Ma.Op.host{}, f)), h)

# The jump
# --------

# the jump how, and y: what Back is behind it
def Jumped(how: Isq.How, +n: Re.Nums, +y: U32) -> Data:
  match how:
    case Isq.How.jump{_, _}:
      {y == 0 : U32}
    case Isq.How.goto{+w, +some}:
      Hp.Ex(U32, op => Hp.Ex(U32, xl => Hp.Ex(U32, xh => Gc.And({op == Isq.How.code(some) : U32}, Gc.And(Re.Is(n, w, xl, xh), {y == Goes(op, xh) : U32})))))

def Goal(+how: Isq.How, +n: Re.Nums, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, y => Gc.And(Jumped(how, n, y), Tu.Turn.back(two, d, v, d1, u, y)))

def lows(b: Bool) -> {U32.and(0, Me.Bit(b)) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def zero(+op: U32, +xh: U32, +e: {U32.is_eq(op, 66) == False{} : Bool}) -> {Goes(op, xh) == 0 : U32}:
  %Equal.sym(Bool, U32.is_eq(op, 66), False{}, e) : {U32.and(Me.Bit(_), Me.Bit(U32.is_eq(xh, 1920))) == 0 : U32}
  lows(U32.is_eq(xh, 1920))

def back.if(b: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Vs(), +ws: Vs(), +f: Tr.From(two, us, d), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +n: U32, +xh: U32, +e: {U32.is_eq(n, 66) == b : Bool}, +hc: S.Vars.has(ws, Ma.Code(), n), h: Gt.Only(b, S.Vars.has(ws, Ma.XHi(), xh))) -> Tu.Turn.back(two, d, v, d1, u, Goes(n, xh)):
  match b h:
    case True{} +hx:
      (us, (ws, (f, (t, (w, back.of(n, xh, ws, u, hc, hx))))))
    case False{} _:
      %Equal.sym(U32, Goes(n, xh), 0, zero(n, xh, e)) : Tu.Turn.back(two, d, v, d1, u, _)
      Hk.back(two, d, v, d1, u, us, ws, f, t, w, n, hc, e)

def back.at(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Vs(), +ws: Vs(), +f: Tr.From(two, us, d), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +n: U32, +xh: U32, h: Has(n, xh, ws)) -> Tu.Turn.back(two, d, v, d1, u, Goes(n, xh)):
  match h:
    case Tuple{+hc, +hx}:
      back.if(U32.is_eq(n, 66), two, d, v, d1, u, us, ws, f, t, w, n, xh, {==}, hc, hx)

def back(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +ws: Vs(), +f: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), g: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1),
  +zo: Ck.Rule, +n: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +i: Mt.Ins(Gr.U(two), zo, m, pc, fp, n, e, d, x1, x2, y1, y2)) -> Tu.Turn.back(two, S.Cpu{pc, fp, alt, sp, acc}, v, d1, u, Goes(n, x2)):
  match g:
    case Tuple{+full, Tuple{Tuple{+hp, Tuple{+hf, _}}, +h2}}:
      back.at(two, S.Cpu{pc, fp, alt, sp, acc}, v, d1, u, us, ws, f, t, w, n, x2, behind.at(n, x2, m, us, ws, m2, K.p2.snd(Gc.And(S.Control.is(m, 0, 0), N.Turn.may(two, us, m)), {R.Run(Ma.Turn(), 0, 0, us, m) == Some{Me.St{ws, m2}} : R.End()}, tm),
        head(n, Gr.U(two), pc, fp, e, d, x1, x2, y1, y2, m, us, ins(Gr.U(two), zo, m, pc, fp, n, e, d, x1, x2, y1, y2, i), full, hp, hf, h2)))

def at(how: Isq.How, +q: Ck.Rule, +n: Re.Nums, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +ws: Vs(), +f: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), i: Isq.How.ins(how, n, Gr.U(two), q, m, pc, fp)) -> Goal(how, n, two, S.Cpu{pc, fp, alt, sp, acc}, v, d1, u):
  match how i:
    case Isq.How.jump{+g, +some} Tuple{+o, Tuple{+e, Tuple{+x1, Tuple{+x2, Tuple{+y1, Tuple{+y2, Tuple{+ho, +i}}}}}}}:
      +op = {Ma.Op.number(Re.Op.here(n, o, g)) : U32}
      (Goes(op, x2), (zero(op, x2, jumps(o, n, g, K.and.l(Isq.How.jumps(o), Bool.pick(Bool, some, Bool.not(U32.is_eq(Ma.Op.number(o), 62)), U32.is_eq(Ma.Op.number(o), 62)), ho))), back(two, pc, fp, alt, sp, acc, v, d1, u, us, m, m2, ws, f, f, tm, t, w, q, op, e, Re.Number(n, g), x1, x2, y1, y2, i)))
    case Isq.How.goto{+x, +some} Tuple{+op, Tuple{+e, Tuple{+d, Tuple{+x1, Tuple{+x2, Tuple{+y1, Tuple{+y2, Tuple{Tuple{_, +ho}, Tuple{+wd, +i}}}}}}}}}:
      (Goes(op, x2), ((op, (x1, (x2, (ho, (wd, {==}))))), back(two, pc, fp, alt, sp, acc, v, d1, u, us, m, m2, ws, f, f, tm, t, w, q, op, e, d, x1, x2, y1, y2, i)))

# LEMMA
def jump(+how: Isq.How, +q: Ck.Rule, +ak: Mo.Asks, +n: Re.Nums, +two: Nat, d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Ho.Jump(how, q, ak, n, two, d, v, d1, u)) -> Goal(how, n, two, d, v, d1, u):
  match d h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+us, Tuple{+m, Tuple{+ws, Tuple{Tuple{Tuple{+f, +w}, Tuple{Tuple{Tuple{+m2, +tm}, +t}, _}}, +i}}}}:
      at(how, q, n, two, pc, fp, alt, sp, acc, v, d1, u, us, m, m2, ws, f, tm, t, w, i)
