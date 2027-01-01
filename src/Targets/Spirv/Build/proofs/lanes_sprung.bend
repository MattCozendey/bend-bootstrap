# The word of a jump that is sure
# ===============================
#
# N.Sure of ./lanes_now.bend speaks of the variables behind the turn. The turn leaves the code of its instruction there, so the word at pc is that of a goto_one, a jump_one or a jump_two. From this word:
# the machine is before no return and no mark, it is not on its way to say the status to the host, and no helper gives up there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/back.bend as Bk
import ../../Link/proofs/cells.bend as Ce
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_enter_numbers.bend as En
import ./lanes_over_run.bend as Ov

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Low() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

# The code c is that of such a jump
# ---------------------------------

def Springs(+c: U32) -> Data:
  Gc.Alt({U32.is_eq(c, 66) == True{} : Bool}, Gc.Alt({U32.is_eq(U32.and(c, 127), 63) == True{} : Bool}, {U32.is_eq(U32.and(c, 127), 64) == True{} : Bool}))

def zero.and(b: U32) -> {U32.and(0, b) == 0 : U32}:
  +b = b
  Equal.trans(U32, U32.and(0, b), U32.and(b, 0), 0, En.comm(0, b), H.u32.and.zero(b))

def and.left(+e: Sh.Exp, +d: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +x: U32, +a: R.Is(e, vs, m, 0), h: R.Is(Ma.And(e, d), vs, m, x)) -> {x == 0 : U32}:
  X.given(U32, U32, {x == 0 : U32}, Me.Exp.eval(d, 0, vs, m), b => Some{U32.and(0, b)}, x,
    (%a : {Maybe.bind(&2, U32, U32, _, +i => Maybe.bind(&2, U32, U32, Me.Exp.eval(d, 0, vs, m), b => Me.Bin.eval(Sh.Bin.and{}, i, b))) == Some{x} : Mu()}; h),
    +b => +p => +q => Equal.trans(U32, x, U32.and(0, b), 0, Equal.sym(U32, U32.and(0, b), x, K.some.inj(U32, U32.and(0, b), x, q)), zero.and(b)))

def and.right(+e: Sh.Exp, +d: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +x: U32, +a: R.Is(d, vs, m, 0), h: R.Is(Ma.And(e, d), vs, m, x)) -> {x == 0 : U32}:
  X.given(U32, U32, {x == 0 : U32}, Me.Exp.eval(e, 0, vs, m), +i => Maybe.bind(&2, U32, U32, Me.Exp.eval(d, 0, vs, m), b => Me.Bin.eval(Sh.Bin.and{}, i, b)), x, h,
    +i => +p => +q => Equal.trans(U32, x, U32.and(i, 0), 0, Equal.sym(U32, U32.and(i, 0), x, K.some.inj(U32, U32.and(i, 0), x, (%a : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.and{}, i, b)) == Some{x} : Mu()}; q))), H.u32.and.zero(i)))

# both sides are 0 wherever they have a value
def or.none(+e: Sh.Exp, +d: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +x: U32, f: @+y: U32 -> @+a: R.Is(e, vs, m, y) -> {y == 0 : U32}, g: @+y: U32 -> @+a: R.Is(d, vs, m, y) -> {y == 0 : U32}, h: R.Is(Ma.Join(e, d), vs, m, x)) -> {x == 0 : U32}:
  X.given(U32, U32, {x == 0 : U32}, Me.Exp.eval(e, 0, vs, m), +i => Maybe.bind(&2, U32, U32, Me.Exp.eval(d, 0, vs, m), b => Me.Bin.eval(Sh.Bin.or{}, i, b)), x, h,
    +i => +p => +q => X.given(U32, U32, {x == 0 : U32}, Me.Exp.eval(d, 0, vs, m), b => Me.Bin.eval(Sh.Bin.or{}, i, b), x, q,
      +j => +r => +t => K.some.inj(U32, x, 0, (%f(i)(p) : {Some{x} == Some{U32.or(_, 0)} : Mu()}; (%g(j)(r) : {Some{x} == Some{U32.or(i, _)} : Mu()}; Equal.sym(Mu(), Some{U32.or(i, j)}, Some{x}, t))))))

def eq.no(+e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +c: U32, +a: R.Is(e, vs, m, c), +no: {U32.is_eq(c, n) == False{} : Bool}) -> R.Is(Ma.Eq(e, Ma.K(n)), vs, m, 0):
  R.bin(Sh.Bin.eq{}, e, Ma.K(n), vs, m, c, n, 0, a, {==}, (%Equal.sym(Bool, U32.is_eq(c, n), False{}, no) : {Some{Me.Bit(_)} == Some{0} : Mu()}; {==}))

def One() -> Sh.Exp:
  Ma.Eq(Low(), Ma.K(63))

def Two() -> Sh.Exp:
  Ma.Eq(Low(), Ma.K(64))

def First() -> Sh.Exp:
  Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Ne(Ma.XH(), Ma.K(1920)))

def Second() -> Sh.Exp:
  Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(One(), Two()))

def none(+ws: Vs(), +u: Mm.Buffers, +c: U32, +x: U32, +hc: La.V(ws, Ma.Code(), c), +h: R.Is(N.Sure(), ws, u, x), +e1: {U32.is_eq(c, 66) == False{} : Bool}, +e2: {U32.is_eq(U32.and(c, 127), 63) == False{} : Bool}, +e3: {U32.is_eq(U32.and(c, 127), 64) == False{} : Bool}) -> {x == 0 : U32}:
  +low = {Ov.code.is(ws, u, c, hc) : R.Is(Low(), ws, u, U32.and(c, 127))}
  +go = {eq.no(Ma.V(Ma.Code()), 66, ws, u, c, hc, e1) : R.Is(G.Op.is(Ma.Op.goto_one{}), ws, u, 0)}
  +one = {eq.no(Low(), 63, ws, u, U32.and(c, 127), low, e2) : R.Is(One(), ws, u, 0)}
  +two = {eq.no(Low(), 64, ws, u, U32.and(c, 127), low, e3) : R.Is(Two(), ws, u, 0)}
  +or = {R.bin(Sh.Bin.or{}, One(), Two(), ws, u, 0, 0, 0, one, two, {==}) : R.Is(Ma.Join(One(), Two()), ws, u, 0)}
  or.none(First(), Second(), ws, u, x, +y => +a => and.left(G.Op.is(Ma.Op.goto_one{}), Ma.Ne(Ma.XH(), Ma.K(1920)), ws, u, y, go, a), +y => +a => and.right(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(One(), Two()), ws, u, y, or, a), h)

def not.zero(-X: Type, +x: U32, +n: {U32.is_ne(x, 0) == True{} : Bool}, +e: {x == 0 : U32}) -> X:
  K.ff(X, (%e : {U32.is_ne(_, 0) == True{} : Bool}; n))

def springs.if(b1: Bool, b2: Bool, b3: Bool, +ws: Vs(), +u: Mm.Buffers, +c: U32, +x: U32, +hc: La.V(ws, Ma.Code(), c), +h: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, +e1: {U32.is_eq(c, 66) == b1 : Bool}, +e2: {U32.is_eq(U32.and(c, 127), 63) == b2 : Bool}, +e3: {U32.is_eq(U32.and(c, 127), 64) == b3 : Bool}) -> Springs(c):
  match b1 b2 b3:
    case True{} _ _:
      Inl{e1}
    case False{} True{} _:
      Inr{Inl{e2}}
    case False{} False{} True{}:
      Inr{Inr{e3}}
    case False{} False{} False{}:
      not.zero(Springs(c), x, n, none(ws, u, c, x, hc, h, e1, e2, e3))

def springs(+ws: Vs(), +u: Mm.Buffers, +c: U32, +x: U32, +hc: La.V(ws, Ma.Code(), c), +h: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}) -> Springs(c):
  springs.if(U32.is_eq(c, 66), U32.is_eq(U32.and(c, 127), 63), U32.is_eq(U32.and(c, 127), 64), ws, u, c, x, hc, h, n, {==}, {==}, {==})

# The word at pc
# --------------

def Sprung(d: S.Cpu, +v: Mm.Buffers) -> Data:
  match d:
    case S.Cpu{+pc, _, _, _, _}:
      Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, pc) == Some{k} : Mu()}, Springs(U32.and(k, 255))))

# after the head, the code is the low byte of the word at pc
def Headed(+v: Mm.Buffers, +pc: U32, +xs: Vs()) -> Data:
  Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, pc) == Some{k} : Mu()}, La.V(xs, Ma.Code(), U32.and(k, 255))))

def headed.at(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +xs: Vs(), +y: Mm.Buffers, +full: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +k: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}) -> Headed(v, pc, xs):
  (k, (r, Ov.head.code(vs, v, pc, k, xs, y, full, hp, r, run)))

def headed(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +xs: Vs(), +y: Mm.Buffers, +full: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y)) -> Headed(v, pc, xs):
  X.given(U32, Me.St, Headed(v, pc, xs), Me.Exp.eval(Sh.Exp.at{3, Ma.V(Ma.Pc())}, 0, vs, v), k => R.Run(Ks.Seq(La.Head.mid(), La.Head.end()), 0, 0, Me.With(U32, vs, Ma.Code(), 0, k), v), Me.St{xs, y}, run,
    +k => +p => _ => headed.at(vs, v, pc, xs, y, full, hp, run, k, (%hp : {Maybe.bind(&2, U32, U32, _, j => Me.Read(v, 3, j)) == Some{k} : Mu()}; p)))

def behind(+v: Mm.Buffers, +pc: U32, +xs: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +q: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, y, ws, u), h: Headed(v, pc, xs)) -> Headed(v, pc, ws):
  match h:
    case Tuple{+k, Tuple{+r, +c}}:
      (k, (r, La.stays(Ks.Turn.sw(), 0, 0, Ma.Code(), U32.and(k, 255), xs, y, ws, u, {==}, q, c)))

def turned(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +ws: Vs(), +u: Mm.Buffers, +full: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Headed(v, pc, ws):
  C.ran(Headed(v, pc, ws), R.Run(Ks.Turn.head(), 0, 0, vs, v), xs => ds => R.Run(Ks.Turn.sw(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    +xs => +y => +h => +q => behind(v, pc, xs, y, ws, u, q, headed(vs, v, pc, xs, y, full, hp, h)))

def sprung.of(+v: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ws: Vs(), +u: Mm.Buffers, +x: U32, +a: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, h: Headed(v, pc, ws)) -> Sprung(S.Cpu{pc, fp, alt, sp, acc}, v):
  match h:
    case Tuple{+k, Tuple{+r, +c}}:
      (k, (r, springs(ws, u, U32.and(k, 255), x, c, a, n)))

# LEMMA
def sprung(+two: Nat, d: S.Cpu, +v: Mm.Buffers, h: Tr.Jumps(True{}, two, d, v)) -> Sprung(d, v):
  match d h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+vs, Tuple{+ws, Tuple{+u, Tuple{+x, Tuple{Tuple{+f, Tuple{Tuple{+hp, _}, _}}, Tuple{Tuple{_, +run}, Tuple{+a, +n}}}}}}}:
      sprung.of(v, pc, fp, alt, sp, acc, ws, u, x, a, n, turned(vs, v, pc, ws, u, Ov.fits.full(vs, f), hp, run))

# What is not there
# -----------------

def Mine(+n: U32) -> Bool:
  Bool.or(U32.is_eq(n, 66), Bool.or(U32.is_eq(n, 63), U32.is_eq(n, 64)))

def low(-X: Type, +c: U32, +n: U32, h: Springs(c), +e: {U32.and(c, 127) == n : U32}, +ne: {Mine(n) == False{} : Bool}) -> X:
  match h:
    case Inl{+a}:
      +q = {Equal.trans(U32, n, U32.and(c, 127), 66, Equal.sym(U32, U32.and(c, 127), n, e), (%Equal.sym(U32, c, 66, U32p.u32.eq(c, 66, a)) : {U32.and(_, 127) == 66 : U32}; {==})) : {n == 66 : U32}}
      K.ft(X, (%q : {Mine(_) == False{} : Bool}; ne))
    case Inr{Inl{+a}}:
      +q = {Equal.trans(U32, n, U32.and(c, 127), 63, Equal.sym(U32, U32.and(c, 127), n, e), U32p.u32.eq(U32.and(c, 127), 63, a)) : {n == 63 : U32}}
      K.ft(X, (%q : {Mine(_) == False{} : Bool}; ne))
    case Inr{Inr{+a}}:
      +q = {Equal.trans(U32, n, U32.and(c, 127), 64, Equal.sym(U32, U32.and(c, 127), n, e), U32p.u32.eq(U32.and(c, 127), 64, a)) : {n == 64 : U32}}
      K.ft(X, (%q : {Mine(_) == False{} : Bool}; ne))

def byte(-X: Type, +k: U32, +n: U32, +h: Springs(U32.and(k, 255)), +e: {U32.and(k, 127) == n : U32}, +ne: {Mine(n) == False{} : Bool}) -> X:
  low(X, U32.and(k, 255), n, h, Equal.trans(U32, U32.and(U32.and(k, 255), 127), U32.and(k, 127), n, Ce.u32.and.assoc(k, 255, 127), e), ne)

def same.word(+v: Mm.Buffers, +pc: U32, +k: U32, +k2: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +r2: {Me.Read(v, 3, pc) == Some{k2} : Mu()}, +s: Springs(U32.and(k, 255))) -> Springs(U32.and(k2, 255)):
  %(Tr.at.one(k, k2, Me.Read(v, 3, pc), r, r2) : {k == k2 : U32}) : Springs(U32.and(_, 255))
  s

# no return
def ret.not(-X: Type, d: S.Cpu, +v: Mm.Buffers, h: Sprung(d, v), r: Ov.Ret(d, v)) -> X:
  match d h r:
    case S.Cpu{+pc, _, _, _, _} Tuple{+k, Tuple{+r1, +s}} Tuple{_, Tuple{+k2, Tuple{+r2, +e}}}:
      low(X, U32.and(k2, 255), 69, same.word(v, pc, k, k2, r1, r2, s), e, {==})

def exit.op(-X: Type, +k: U32, +s: Springs(U32.and(k, 255)), e: N.Exits.op(k)) -> X:
  match e:
    case Inl{+e}:
      byte(X, k, 41, s, e, {==})
    case Inr{Inl{+e}}:
      byte(X, k, 0, s, e, {==})
    case Inr{Inr{+e}}:
      byte(X, k, 70, s, e, {==})

# not behind the run
def exit.not(-X: Type, d: S.Cpu, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: Sprung(d, v), r: N.Exits(d, v)) -> X:
  match d h r:
    case S.Cpu{_, _, _, _, _} _ Tuple{_, Inl{+o}}:
      Ov.five.not(X, v, 0, {==}, o, z)
    case S.Cpu{+pc, _, _, _, _} Tuple{+k, Tuple{+r1, +s}} Tuple{_, Inr{Tuple{+k2, Tuple{+r2, +e}}}}:
      exit.op(X, k2, same.word(v, pc, k, k2, r1, r2, s), e)

# no mark
def bulk.not(-X: Type, +two: Nat, d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d3: S.Cpu, +w: Mm.Buffers, h: Sprung(d, v), s: Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d2, u, gs)) -> X:
  match d h s:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+k, Tuple{+r, +e}} Tuple{_, Tuple{+vs, Tuple{+ws, Tuple{Tuple{_, Tuple{Tuple{+a, _}, _}}, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+p2, Tuple{+k2, Tuple{+a2, Tuple{+r2, Tuple{+m, _}}}}}}, _}}}, _}}}}}:
      +ep = {Tr.at.one(p2, pc, Me.At(U32, vs, Ma.Pc(), 0), a2, a) : {p2 == pc : U32}}
      byte(X, k2, 61, same.word(v, pc, k, k2, r, (%ep : {Me.Read(v, 3, _) == Some{k2} : Mu()}; r2), e), m, {==})

# No helper gives up there
# ------------------------

def far(b: Bool, +c: U32, +n: U32, +h: Springs(c), +same: {U32.and(n, 127) == n : U32}, +ne: {Mine(n) == False{} : Bool}, +e: {U32.is_eq(c, n) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      low({True{} == False{} : Bool}, c, n, h, (%Equal.sym(U32, c, n, U32p.u32.eq(c, n, e)) : {U32.and(_, 127) == n : U32}; same), ne)

def keeps.up(+xs: Vs(), +u: Mm.Buffers, +c: U32, +y: U32, +s: Springs(c), +hc: La.V(xs, Ma.Code(), c), +h: R.Is(N.Gives.out(), xs, u, y)) -> {y == 0 : U32}:
  +a = {eq.no(Ma.V(Ma.Code()), 57, xs, u, c, hc, far(U32.is_eq(c, 57), c, 57, s, {==}, {==}, {==})) : R.Is(G.Op.is(Ma.Op.flat_set{}), xs, u, 0)}
  +b = {eq.no(Ma.V(Ma.Code()), 43, xs, u, c, hc, far(U32.is_eq(c, 43), c, 43, s, {==}, {==}, {==})) : R.Is(G.Op.is(Ma.Op.flat_get{}), xs, u, 0)}
  +r = {Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8))) : Sh.Exp}
  or.none(G.Op.is(Ma.Op.flat_set{}), Ma.And(G.Op.is(Ma.Op.flat_get{}), r), xs, u, y, +z => +h1 => Tr.at.one(z, 0, Me.Exp.eval(G.Op.is(Ma.Op.flat_set{}), 0, xs, u), h1, a), +z => +h1 => and.left(G.Op.is(Ma.Op.flat_get{}), r, xs, u, z, b, h1), h)

def gives.at(-X: Type, +pc: U32, +u: Mm.Buffers, +xs: Vs(), +y: U32, +n: {U32.is_ne(y, 0) == True{} : Bool}, +g: R.Is(N.Gives.out(), xs, u, y), +k: U32, +r: {Me.Read(u, 3, pc) == Some{k} : Mu()}, +s: Springs(U32.and(k, 255)), h: Headed(u, pc, xs)) -> X:
  match h:
    case Tuple{+k2, Tuple{+r2, +c}}:
      not.zero(X, y, n, keeps.up(xs, u, U32.and(k2, 255), y, same.word(u, pc, k, k2, r, r2, s), c, g))

def gives.not(-X: Type, +two: Nat, d: S.Cpu, +u: Mm.Buffers, h: Sprung(d, u), g: Tu.Gives.up(two, d, u)) -> X:
  match d h g:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+k, Tuple{+r, +s}} Tuple{+xs, Tuple{+y, Tuple{+run, Tuple{+a, +n}}}}:
      gives.at(X, pc, u, xs, y, n, a, k, r, s, headed(S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), u, pc, xs, u, (Nil{}, {==}), {==}, run))

# what the host puts leaves the word at pc
def sprung.host(d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +e3: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: Sprung(d, w)) -> Sprung(d, v):
  match d h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+k, Tuple{+r, s}}:
      (k, (Bk.told(v, w, pc, k, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), e3), r), s))

def hosts(q: Tr.Acts(), +two: Nat, +z2: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +ks: N.Halfs(), h: Tu.Hosts(q), t: Tr.Track(q, two, z2, u, zh, vh, ks), +s: Sprung(zh, vh)) -> Sprung(z2, u):
  match q h t:
    case Nil{} _ Tuple{+a, Tuple{+b, _}}:
      %a : Sprung(_, u)
      %b : Sprung(zh, _)
      s
    case Con{Tr.Act.host{+w}, +rest} h Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ls, Tuple{Tuple{Tuple{+ed, _}, +p}, Tuple{_, t}}}}}}:
      +r = {hosts(rest, two, d1, y, zh, vh, ls, h, t, s) : Sprung(d1, y)}
      sprung.host(z2, u, y, Ov.host.code(u, y, two, p), (%ed : Sprung(_, y); r))
    case Con{Tr.Act.turn{}, _} h _:
      Empty.absurd(Sprung(z2, u), h)
    case Con{Tr.Act.bulk{_, _}, _} h _:
      Empty.absurd(Sprung(z2, u), h)

# It is no return from a collection
# ---------------------------------

def Of() -> Sh.Exp:
  Ma.Eq(Ma.XH(), Ma.K(1920))

def Other() -> Sh.Exp:
  Ma.Ne(Ma.XH(), Ma.K(1920))

# XH is h
def back.h(b: Bool, +ws: Vs(), +u: Mm.Buffers, +x: U32, +y: U32, +h: U32, +hc: La.V(ws, Ma.Code(), 66), +hh: R.Is(Ma.XH(), ws, u, h), +a: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, +k: R.Is(N.Back(), ws, u, y), +e: {U32.is_eq(h, 1920) == b : Bool}) -> {y == 0 : U32}:
  match b:
    case False{}:
      and.right(G.Op.is(Ma.Op.goto_one{}), Of(), ws, u, y, eq.no(Ma.XH(), 1920, ws, u, h, hh, e), k)
    case True{}:
      +q = {U32p.u32.eq(h, 1920, e) : {h == 1920 : U32}}
      +o = {R.bin(Sh.Bin.ne{}, Ma.XH(), Ma.K(1920), ws, u, h, 1920, 0, hh, {==}, (%Equal.sym(U32, h, 1920, q) : {Some{Me.Bit(U32.is_ne(_, 1920))} == Some{0} : Mu()}; {==})) : R.Is(Other(), ws, u, 0)}
      +s = {R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(7), ws, u, 66, 7, 0, hc, {==}, {==}) : R.Is(Ma.Shr(Ma.V(Ma.Code()), 7), ws, u, 0)}
      not.zero({y == 0 : U32}, x, n, or.none(First(), Second(), ws, u, x, +z => +i => and.right(G.Op.is(Ma.Op.goto_one{}), Other(), ws, u, z, o, i), +z => +i => and.left(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(One(), Two()), ws, u, z, s, i), a))

def back.some(+ws: Vs(), +u: Mm.Buffers, +x: U32, +y: U32, +hc: La.V(ws, Ma.Code(), 66), +a: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, +k: R.Is(N.Back(), ws, u, y), h: Sigma<&2, &2, U32, z => R.Is(Ma.XH(), ws, u, z)>) -> {y == 0 : U32}:
  match h:
    case Tuple{+z, +e}:
      back.h(U32.is_eq(z, 1920), ws, u, x, y, z, hc, e, a, n, k, {==})

def back.if(b: Bool, +ws: Vs(), +u: Mm.Buffers, +c: U32, +x: U32, +y: U32, +full: La.Fits(ws), +hc: La.V(ws, Ma.Code(), c), +a: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, +k: R.Is(N.Back(), ws, u, y), +e: {U32.is_eq(c, 66) == b : Bool}) -> {y == 0 : U32}:
  match b:
    case False{}:
      and.left(G.Op.is(Ma.Op.goto_one{}), Of(), ws, u, y, eq.no(Ma.V(Ma.Code()), 66, ws, u, c, hc, e), k)
    case True{}:
      back.some(ws, u, x, y, (%(U32p.u32.eq(c, 66, e) : {c == 66 : U32}) : La.V(ws, Ma.Code(), _); hc), a, n, k, La.total(Ma.XH(), ws, u, {==}, full))

def back.of(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +vs: Vs(), +ws: Vs(), +u: Mm.Buffers, +x: U32, +f: Tr.From(two, vs, d), +r: N.Turned(two, vs, v, ws, u), +full: La.Fits(ws), +a: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, h: Sigma<&2, &2, U32, c => R.Is(Ma.V(Ma.Code()), ws, u, c)>, k: Sigma<&2, &2, U32, y => R.Is(N.Back(), ws, u, y)>) -> Tr.Backs(False{}, two, d, v):
  match h k:
    case Tuple{+c, +hc} Tuple{+y, +e}:
      (vs, (ws, (u, (y, (f, (r, (e, (%Equal.sym(U32, y, 0, back.if(U32.is_eq(c, 66), ws, u, c, x, y, full, hc, a, n, e, {==})) : {U32.is_ne(_, 0) == False{} : Bool}; {==}))))))))

def code.some(+ws: Vs(), +u: Mm.Buffers, +full: La.Fits(ws)) -> Sigma<&2, &2, U32, c => R.Is(Ma.V(Ma.Code()), ws, u, c)>:
  La.total(Ma.V(Ma.Code()), ws, u, {==}, full)

def back.val.of(+ws: Vs(), +u: Mm.Buffers, h: Sigma<&2, &2, U32, c => R.Is(Ma.V(Ma.Code()), ws, u, c)>, k: Sigma<&2, &2, U32, z => R.Is(Ma.XH(), ws, u, z)>) -> Sigma<&2, &2, U32, y => R.Is(N.Back(), ws, u, y)>:
  match h k:
    case Tuple{+c, +a} Tuple{+z, +b}:
      +p = {Me.Bit(U32.is_eq(c, 66)) : U32}
      +q = {Me.Bit(U32.is_eq(z, 1920)) : U32}
      (U32.and(p, q), R.bin(Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Of(), ws, u, p, q, U32.and(p, q), R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(66), ws, u, c, 66, p, a, {==}, {==}), R.bin(Sh.Bin.eq{}, Ma.XH(), Ma.K(1920), ws, u, z, 1920, q, b, {==}, {==}), {==}))

def back.value(+ws: Vs(), +u: Mm.Buffers, +full: La.Fits(ws)) -> Sigma<&2, &2, U32, y => R.Is(N.Back(), ws, u, y)>:
  back.val.of(ws, u, code.some(ws, u, full), La.total(Ma.XH(), ws, u, {==}, full))

def back.full(+two: Nat, +d: S.Cpu, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, f: Tr.From(two, vs, d), r: N.Turned(two, vs, v, ws, u)) -> La.Fits(ws):
  match f r:
    case Tuple{+f, _} Tuple{_, +run}:
      Ov.fits.full(ws, Gt.turn.full(vs, v, ws, u, f, run))

def back.at(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +vs: Vs(), +ws: Vs(), +u: Mm.Buffers, +x: U32, +f: Tr.From(two, vs, d), +r: N.Turned(two, vs, v, ws, u), +full: La.Fits(ws), +a: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}) -> Tr.Backs(False{}, two, d, v):
  back.of(two, d, v, vs, ws, u, x, f, r, full, a, n, code.some(ws, u, full), back.value(ws, u, full))

# LEMMA
def back.not(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Tr.Jumps(True{}, two, d, v)) -> Tr.Backs(False{}, two, d, v):
  match h:
    case Tuple{+vs, Tuple{+ws, Tuple{+u, Tuple{+x, Tuple{+f, Tuple{+r, Tuple{+a, +n}}}}}}}:
      back.at(two, d, v, vs, ws, u, x, f, r, back.full(two, d, vs, v, ws, u, f, r), a, n)

# No helper gives up in this turn
# -------------------------------

def poor.at(+ws: Vs(), +u: Mm.Buffers, +c: U32, +s: Springs(c), +hc: La.V(ws, Ma.Code(), c), h: Sigma<&2, &2, U32, z => R.Is(Ma.X(), ws, u, z)>) -> R.Is(N.Gives.out(), ws, u, 0):
  match h:
    case Tuple{+z, +e}:
      +a = {Me.Bit(U32.is_eq(c, 57)) : U32}
      +b = {Me.Bit(U32.is_eq(c, 43)) : U32}
      +i = {Me.Bit(U32.is_ge(z, 64)) : U32}
      +j = {Me.Bit(U32.is_eq(z, 8)) : U32}
      +t = {R.bin(Sh.Bin.or{}, Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)), ws, u, i, j, U32.or(i, j), R.bin(Sh.Bin.ge{}, Ma.X(), Ma.K(64), ws, u, z, 64, i, e, {==}, {==}), R.bin(Sh.Bin.eq{}, Ma.X(), Ma.K(8), ws, u, z, 8, j, e, {==}, {==}), {==}) : R.Is(Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8))), ws, u, U32.or(i, j))}
      +r = {R.bin(Sh.Bin.and{}, G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8))), ws, u, b, U32.or(i, j), U32.and(b, U32.or(i, j)), R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(43), ws, u, c, 43, b, hc, {==}, {==}), t, {==}) : R.Is(Ma.And(G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)))), ws, u, U32.and(b, U32.or(i, j)))}
      +y = {U32.or(a, U32.and(b, U32.or(i, j))) : U32}
      +o = {R.bin(Sh.Bin.or{}, G.Op.is(Ma.Op.flat_set{}), Ma.And(G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)))), ws, u, a, U32.and(b, U32.or(i, j)), y, R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(57), ws, u, c, 57, a, hc, {==}, {==}), r, {==}) : R.Is(N.Gives.out(), ws, u, y)}
      %(keeps.up(ws, u, c, y, s, hc, o) : {y == 0 : U32}) : R.Is(N.Gives.out(), ws, u, _)
      o

def poor.some(+ws: Vs(), +u: Mm.Buffers, +x: U32, +full: La.Fits(ws), +a: R.Is(N.Sure(), ws, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, h: Sigma<&2, &2, U32, c => R.Is(Ma.V(Ma.Code()), ws, u, c)>) -> R.Is(N.Gives.out(), ws, u, 0):
  match h:
    case Tuple{+c, +hc}:
      poor.at(ws, u, c, springs(ws, u, c, x, hc, a, n), hc, La.total(Ma.X(), ws, u, {==}, full))

# LEMMA
def poor.of(l: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Tr.Jumps(True{}, two, d, v)) -> Tr.Poor(l, two, d, v):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ Tuple{+vs, Tuple{+ws, Tuple{+u, Tuple{+x, Tuple{+f, Tuple{+r, Tuple{+a, +n}}}}}}}:
      +full = {back.full(two, d, vs, v, ws, u, f, r) : La.Fits(ws)}
      (vs, (ws, (u, (f, (r, poor.some(ws, u, x, full, a, n, code.some(ws, u, full)))))))
