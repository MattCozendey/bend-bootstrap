# compiler: a run of alloc
# ========================
#
# alloc(n) (Cir.alloc) gives the input's address a = Cir.input.at(k) with
# the memory grown to the pages that Cir.alloc.pages gives, or -1 when that
# gives none (af.done): by the cases of its four tests, the end a + n wraps
# (c1) or is past 2^32 - 16 (c2), the memory holds the pages already (c3),
# or the limit allows them (c4); each path is a fixed run of at most 41
# steps, for any module types ts and functions fns.

import Base
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../need_big.bend as N
import ./module_round_trip.bend as M
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_relation.bend as Q

# Small helpers
# -------------

def af.tz.t(b: Bool, e: {b == True{} : Bool}) -> {U32.is_zero(Bool.to_u32(b)) == False{} : Bool}:
  %Equal.sym(Bool, b, True{}, e) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}
  {==}

def af.tz.f(b: Bool, e: {b == False{} : Bool}) -> {U32.is_zero(Bool.to_u32(b)) == True{} : Bool}:
  %Equal.sym(Bool, b, False{}, e) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}
  {==}

def af.br.ok(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +v: U32, ez: {U32.is_zero(v) == False{} : Bool},
  +rest: List<&2, Wa.Wasm.Instr>, +acc: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +L: List<&2, U32>, +mm: Wa.Wasm.Memory) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, rest}, Con{Wa.Wasm.Label{0n, None{}, acc, 0n}, ls}, 1n, [v], L, [], mm)) ==
    Q.Cfg(acc, ls, 1n, [], L, [], mm) : S.MStep}:
  %Equal.sym(Bool, U32.is_zero(v), False{}, ez) :
    {S.mstep.of(Wa.Wasm.step.br_if.if(_, 0, rest, Con{Wa.Wasm.Label{0n, None{}, acc, 0n}, ls}, 1n, [], L, mm), []) ==
      Q.Cfg(acc, ls, 1n, [], L, [], mm) : S.MStep}
  {==}

def af.br.no(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +v: U32, ez: {U32.is_zero(v) == True{} : Bool},
  +rest: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +L: List<&2, U32>, +mm: Wa.Wasm.Memory) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, rest}, ls, 1n, [v], L, [], mm)) ==
    Q.Cfg(rest, ls, 1n, [], L, [], mm) : S.MStep}:
  %Equal.sym(Bool, U32.is_zero(v), True{}, ez) :
    {S.mstep.of(Wa.Wasm.step.br_if.if(_, 0, rest, ls, 1n, [], L, mm), []) ==
      Q.Cfg(rest, ls, 1n, [], L, [], mm) : S.MStep}
  {==}

def af.W.subadd(+n: Nat, +x: Word(n), +p: Word(n), c: Bool) ->
  {Word.adc(n, Word.adc(n, x, p, True{}, c), p, False{}, Bool.not(c)) == x : Word(n)}:
  match n:
    case 0n:
      match x p:
        case WNil{} WNil{}:
          {==}
    case 1n+q:
      match x p c:
        case WCon{False{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, af.W.subadd(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, af.W.subadd(q, xt, pt, True{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, af.W.subadd(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, af.W.subadd(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, af.W.subadd(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, af.W.subadd(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, af.W.subadd(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, af.W.subadd(q, xt, pt, True{}))

def af.U32.subadd(+x: U32, +p: U32) -> {U32.add(U32.sub(x, p), p) == x : U32}:
  match x p:
    case U32{+xw} U32{+pw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, Word.adc(32n, xw, pw, True{}, True{}), pw, False{}, False{}), xw, af.W.subadd(32n, xw, pw, True{}))

def af.U32.addsub(+p: U32, +x: U32) -> {U32.add(p, U32.sub(x, p)) == x : U32}:
  Equal.trans(U32, U32.add(p, U32.sub(x, p)), U32.add(U32.sub(x, p), p), x, U32.add_comm(p, U32.sub(x, p)), af.U32.subadd(x, p))

def af.ge.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(y, x)) -> {Cmp.is_ge(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_trans(1n+x, y, x, r, h)))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def af.ge.of(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_ge(a, b) == True{} : Bool}:
  af.ge.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def af.nle.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_le(c) == False{} : Bool}) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n+y, x), N.true_ne_false(e))
    case EQ{}:
      Empty.absurd(N.Le(1n+y, x), N.true_ne_false(e))
    case GT{}:
      r

def af.nle.u32(+a: U32, +b: U32, e: {U32.is_le(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  af.nle.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def af.inc.add1(+x: U32) -> {U32.add(x, 1) == U32.inc(x) : U32}:
  Equal.trans(U32, U32.add(x, U32.inc(0)), U32.inc(U32.add(x, 0)), U32.inc(x), Z.add.inc(x, 0),
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(x, 0), x, Y.U32.add_zero(x)))

# The frames
# ----------

def af.a(+k: U32) -> U32:
  Cr.Cir.input.at(k)

def af.E(+k: U32, +len: U32) -> U32:
  U32.add(af.a(k), len)

# the pages that the end needs, as alloc computes them
def af.need(+k: U32, +len: U32) -> U32:
  U32.add(U32.shrn(U32.sub(af.E(k, len), 1), 16n), 1)

def af.LB() -> Wa.Wasm.Label:
  Wa.Wasm.Label{0n, None{}, [Cr.Cir.i.get(2)], 0n}

def af.LG(+k: U32) -> Wa.Wasm.Label:
  Wa.Wasm.Label{0n, None{}, [Cr.Cir.i.const(af.a(k)), Cr.Cir.i.set(2)], 0n}

# the inner block: the growth
def af.G(+k: U32) -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(3), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.le_u{}), Wa.Wasm.Instr.br_if{0},
   Cr.Cir.i.get(3), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}), Wa.Wasm.Instr.memory_grow{},
   Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}]

def af.G1() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(3), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}), Wa.Wasm.Instr.memory_grow{},
   Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}]

# the outer block after its first test, and after its second
def af.B2(+k: U32) -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(1), Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.sub{}), Cr.Cir.i.const(16), Cr.Cir.i.op(Wa.Wasm.Op.shr_u{}),
   Cr.Cir.i.const(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Cr.Cir.i.set(3),
   Cr.Cir.i.block(af.G(k)),
   Cr.Cir.i.const(af.a(k)), Cr.Cir.i.set(2)]

def af.B1(+k: U32) -> List<&2, Wa.Wasm.Instr>:
  Con{Cr.Cir.i.get(1), Con{Cr.Cir.i.const(4294967280), Con{Cr.Cir.i.op(Wa.Wasm.Op.gt_u{}), Con{Wa.Wasm.Instr.br_if{0}, af.B2(k)}}}}

def af.L1(+k: U32, +len: U32) -> List<&2, U32>:
  [len, af.E(k, len), 4294967295, 0]

def af.L2(+k: U32, +len: U32) -> List<&2, U32>:
  [len, af.E(k, len), 4294967295, af.need(k, len)]

def af.L3(+k: U32, +len: U32) -> List<&2, U32>:
  [len, af.E(k, len), af.a(k), af.need(k, len)]

def af.fr0(+k: U32, +len: U32) -> Wa.Wasm.Frame:
  Wa.Wasm.Frame{M.body(Cr.Cir.alloc(k)), [], 1n, [], [len, 0, 0, 0]}

# The paths
# ---------

def af.s1(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +mm: Wa.Wasm.Memory) ->
  {S.msteps(10n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}) ==
    Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.B1(k)}, [af.LB()], 1n, [Bool.to_u32(U32.is_lt(af.E(k, len), af.a(k)))], af.L1(k, len), [], mm) : S.MStep}:
  {==}

def af.s2(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +mm: Wa.Wasm.Memory) ->
  {S.msteps(3n, ts, fns, Q.Cfg(af.B1(k), [af.LB()], 1n, [], af.L1(k, len), [], mm)) ==
    Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.B2(k)}, [af.LB()], 1n, [Bool.to_u32(U32.is_gt(af.E(k, len), 4294967280))], af.L1(k, len), [], mm) : S.MStep}:
  {==}

def af.s3(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  {S.msteps(12n, ts, fns, Q.Cfg(af.B2(k), [af.LB()], 1n, [], af.L1(k, len), [], Wa.Wasm.Memory{p, lim, gs, B})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.G1()}, [af.LG(k), af.LB()], 1n, [Bool.to_u32(U32.is_le(af.need(k, len), p))], af.L2(k, len),
      [], Wa.Wasm.Memory{p, lim, gs, B}) : S.MStep}:
  {==}

# a test that fails out of the outer block: alloc gives -1
def af.out(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +L: List<&2, U32>, +mm: Wa.Wasm.Memory, +rest: List<&2, Wa.Wasm.Instr>,
  +v: U32, ez: {U32.is_zero(v) == False{} : Bool}, eL: {List.get(&2, U32, L, 2n) == Some{4294967295} : Maybe<&2, U32>}) ->
  {S.msteps(3n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, rest}, [af.LB()], 1n, [v], L, [], mm)) == S.MStep.done{[4294967295], mm} : S.MStep}:
  S.steps.then(1n, 2n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, rest}, [af.LB()], 1n, [v], L, [], mm),
    Q.Cfg([Cr.Cir.i.get(2)], [], 1n, [], L, [], mm),
    S.MStep.done{[4294967295], mm}, af.br.ok(ts, fns, v, ez, rest, [Cr.Cir.i.get(2)], [], L, mm),
    %eL : {S.msteps(2n, ts, fns, Q.Cfg([Cr.Cir.i.get(2)], [], 1n, [], L, [], mm)) == S.MStep.done{[Maybe.default(&2, U32, _, 0)], mm} : S.MStep}
    {==})

def af.p1(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +mm: Wa.Wasm.Memory, e1: {U32.is_lt(af.E(k, len), af.a(k)) == True{} : Bool}) ->
  {S.msteps(13n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}) == S.MStep.done{[4294967295], mm} : S.MStep}:
  S.steps.then(10n, 3n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm},
    Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.B1(k)}, [af.LB()], 1n, [Bool.to_u32(U32.is_lt(af.E(k, len), af.a(k)))], af.L1(k, len), [], mm),
    S.MStep.done{[4294967295], mm}, af.s1(ts, fns, k, len, mm),
    af.out(ts, fns, af.L1(k, len), mm, af.B1(k), Bool.to_u32(U32.is_lt(af.E(k, len), af.a(k))), af.tz.t(U32.is_lt(af.E(k, len), af.a(k)), e1), {==}))

# the first test passes
def af.q1(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +mm: Wa.Wasm.Memory, e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}) ->
  {S.msteps(11n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}) == Q.Cfg(af.B1(k), [af.LB()], 1n, [], af.L1(k, len), [], mm) : S.MStep}:
  S.steps.then(10n, 1n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm},
    Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.B1(k)}, [af.LB()], 1n, [Bool.to_u32(U32.is_lt(af.E(k, len), af.a(k)))], af.L1(k, len), [], mm),
    Q.Cfg(af.B1(k), [af.LB()], 1n, [], af.L1(k, len), [], mm), af.s1(ts, fns, k, len, mm),
    af.br.no(ts, fns, Bool.to_u32(U32.is_lt(af.E(k, len), af.a(k))), af.tz.f(U32.is_lt(af.E(k, len), af.a(k)), e1), af.B1(k), [af.LB()], af.L1(k, len), mm))

def af.p2(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +mm: Wa.Wasm.Memory, e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool},
  e2: {U32.is_gt(af.E(k, len), 4294967280) == True{} : Bool}) ->
  {S.msteps(17n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}) == S.MStep.done{[4294967295], mm} : S.MStep}:
  +C1 = Q.Cfg(af.B1(k), [af.LB()], 1n, [], af.L1(k, len), [], mm)
  +v = Bool.to_u32(U32.is_gt(af.E(k, len), 4294967280))
  +C2 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.B2(k)}, [af.LB()], 1n, [v], af.L1(k, len), [], mm)
  S.steps.then(11n, 6n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}, C1, S.MStep.done{[4294967295], mm}, af.q1(ts, fns, k, len, mm, e1),
    S.steps.then(3n, 3n, ts, fns, C1, C2, S.MStep.done{[4294967295], mm}, af.s2(ts, fns, k, len, mm),
      af.out(ts, fns, af.L1(k, len), mm, af.B2(k), v, af.tz.t(U32.is_gt(af.E(k, len), 4294967280), e2), {==})))

# both tests pass: the pages, tested against those of the memory
def af.q2(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, e2: {U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool}) ->
  {S.msteps(27n, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
    Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.G1()}, [af.LG(k), af.LB()], 1n, [Bool.to_u32(U32.is_le(af.need(k, len), p))], af.L2(k, len),
      [], Wa.Wasm.Memory{p, lim, gs, B}) : S.MStep}:
  +mm = {Wa.Wasm.Memory{p, lim, gs, B} : Wa.Wasm.Memory}
  +C1 = Q.Cfg(af.B1(k), [af.LB()], 1n, [], af.L1(k, len), [], mm)
  +v = Bool.to_u32(U32.is_gt(af.E(k, len), 4294967280))
  +C2 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.B2(k)}, [af.LB()], 1n, [v], af.L1(k, len), [], mm)
  +C3 = Q.Cfg(af.B2(k), [af.LB()], 1n, [], af.L1(k, len), [], mm)
  +C4 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.G1()}, [af.LG(k), af.LB()], 1n, [Bool.to_u32(U32.is_le(af.need(k, len), p))], af.L2(k, len), [], mm)
  S.steps.then(11n, 16n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}, C1, C4, af.q1(ts, fns, k, len, mm, e1),
    S.steps.then(3n, 13n, ts, fns, C1, C2, C4, af.s2(ts, fns, k, len, mm),
      S.steps.then(1n, 12n, ts, fns, C2, C3, C4, af.br.no(ts, fns, v, af.tz.f(U32.is_gt(af.E(k, len), 4294967280), e2), af.B2(k), [af.LB()], af.L1(k, len), mm),
        af.s3(ts, fns, k, len, p, lim, gs, B))))

# the end of the outer block: alloc gives a
def af.fin(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +mm: Wa.Wasm.Memory) ->
  {S.msteps(5n, ts, fns, Q.Cfg([Cr.Cir.i.const(af.a(k)), Cr.Cir.i.set(2)], [af.LB()], 1n, [], af.L2(k, len), [], mm)) ==
    S.MStep.done{[af.a(k)], mm} : S.MStep}:
  {==}

# the memory holds the pages already
def af.p3(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, e2: {U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool},
  e3: {U32.is_le(af.need(k, len), p) == True{} : Bool}) ->
  {S.msteps(33n, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) == S.MStep.done{[af.a(k)], Wa.Wasm.Memory{p, lim, gs, B}} : S.MStep}:
  +mm = {Wa.Wasm.Memory{p, lim, gs, B} : Wa.Wasm.Memory}
  +v = Bool.to_u32(U32.is_le(af.need(k, len), p))
  +C4 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.G1()}, [af.LG(k), af.LB()], 1n, [v], af.L2(k, len), [], mm)
  +C5 = Q.Cfg([Cr.Cir.i.const(af.a(k)), Cr.Cir.i.set(2)], [af.LB()], 1n, [], af.L2(k, len), [], mm)
  S.steps.then(27n, 6n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}, C4, S.MStep.done{[af.a(k)], mm}, af.q2(ts, fns, k, len, p, lim, gs, B, e1, e2),
    S.steps.then(1n, 5n, ts, fns, C4, C5, S.MStep.done{[af.a(k)], mm},
      af.br.ok(ts, fns, v, af.tz.t(U32.is_le(af.need(k, len), p), e3), af.G1(), [Cr.Cir.i.const(af.a(k)), Cr.Cir.i.set(2)], [af.LB()], af.L2(k, len), mm),
      af.fin(ts, fns, k, len, mm)))

# the growth, to its memory.grow
def af.s4(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  {S.msteps(3n, ts, fns, Q.Cfg(af.G1(), [af.LG(k), af.LB()], 1n, [], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B})) ==
    Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(af.need(k, len), p)], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B}) : S.MStep}:
  {==}

def af.C4(+k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) -> S.MStep:
  Q.Cfg([Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}], [af.LG(k), af.LB()], 1n, [p], af.L2(k, len),
    [], Wa.Wasm.Memory{af.need(k, len), lim, S.Drop(1n, gs), B})

# memory.grow by need - p, within the limit: need pages
def af.grow(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +e4: {U32.is_le(af.need(k, len), lim) == True{} : Bool}, +hge: {U32.is_ge(af.need(k, len), p) == True{} : Bool},
  +hgr: {Wa.Wasm.grants(gs) == True{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(af.need(k, len), p)], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B})) == af.C4(k, len, p, lim, gs, B) : S.MStep}:
  +nd = af.need(k, len)
  +R = {[Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}
  +LS = {[af.LG(k), af.LB()] : List<&2, Wa.Wasm.Label>}
  %Equal.sym(U32, U32.add(p, U32.sub(nd, p)), nd, af.U32.addsub(p, nd)) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == af.C4(k, len, p, lim, gs, B) : S.MStep}
  %Equal.sym(Bool, U32.is_ge(nd, p), True{}, hge) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(_, U32.is_le(nd, lim)), p, nd, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == af.C4(k, len, p, lim, gs, B) : S.MStep}
  %Equal.sym(Bool, U32.is_le(nd, lim), True{}, e4) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(True{}, _), p, nd, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == af.C4(k, len, p, lim, gs, B) : S.MStep}
  %Equal.sym(Bool, Wa.Wasm.grants(gs), True{}, hgr) :
    {S.mstep.of(Wa.Wasm.step.grown(_, p, nd, lim, S.Drop(1n, gs), B, R, LS, 1n, [], af.L2(k, len)), []) == af.C4(k, len, p, lim, gs, B) : S.MStep}
  {==}

# memory.grow by need - p, within the limit, refused by the engine: -1
# after taking its answer
def af.refused(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +e4: {U32.is_le(af.need(k, len), lim) == True{} : Bool}, +hge: {U32.is_ge(af.need(k, len), p) == True{} : Bool},
  +hgr: {Wa.Wasm.grants(gs) == False{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(af.need(k, len), p)], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B})) ==
    Q.Cfg([Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}], [af.LG(k), af.LB()], 1n, [4294967295], af.L2(k, len),
      [], Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}) : S.MStep}:
  +nd = af.need(k, len)
  +R = {[Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}
  +LS = {[af.LG(k), af.LB()] : List<&2, Wa.Wasm.Label>}
  +G = Q.Cfg(R, LS, 1n, [4294967295], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B})
  %Equal.sym(U32, U32.add(p, U32.sub(nd, p)), nd, af.U32.addsub(p, nd)) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == G : S.MStep}
  %Equal.sym(Bool, U32.is_ge(nd, p), True{}, hge) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(_, U32.is_le(nd, lim)), p, nd, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == G : S.MStep}
  %Equal.sym(Bool, U32.is_le(nd, lim), True{}, e4) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(True{}, _), p, nd, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == G : S.MStep}
  %Equal.sym(Bool, Wa.Wasm.grants(gs), False{}, hgr) :
    {S.mstep.of(Wa.Wasm.step.grown(_, p, nd, lim, S.Drop(1n, gs), B, R, LS, 1n, [], af.L2(k, len)), []) == G : S.MStep}
  {==}

def af.and.f(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# memory.grow past the limit: -1
def af.nogrow(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +e4: {U32.is_le(af.need(k, len), lim) == False{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(af.need(k, len), p)], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B})) ==
    Q.Cfg([Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}], [af.LG(k), af.LB()], 1n, [4294967295], af.L2(k, len),
      [], Wa.Wasm.Memory{p, lim, gs, B}) : S.MStep}:
  +nd = af.need(k, len)
  +R = {[Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}] : List<&2, Wa.Wasm.Instr>}
  +LS = {[af.LG(k), af.LB()] : List<&2, Wa.Wasm.Label>}
  +G = Q.Cfg(R, LS, 1n, [4294967295], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B})
  %Equal.sym(U32, U32.add(p, U32.sub(nd, p)), nd, af.U32.addsub(p, nd)) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == G : S.MStep}
  %Equal.sym(Bool, U32.is_le(nd, lim), False{}, e4) :
    {S.mstep.of(Wa.Wasm.step.within(Bool.and(U32.is_ge(nd, p), _), p, nd, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == G : S.MStep}
  %Equal.sym(Bool, Bool.and(U32.is_ge(nd, p), False{}), False{}, af.and.f(U32.is_ge(nd, p))) :
    {S.mstep.of(Wa.Wasm.step.within(_, p, nd, lim, gs, B, R, LS, 1n, [], af.L2(k, len)), []) == G : S.MStep}
  {==}

# after the growth: p is not -1, so on to the end
def af.tail(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +hp: {U32.is_eq(p, 4294967295) == False{} : Bool}) ->
  {S.msteps(9n, ts, fns, af.C4(k, len, p, lim, gs, B)) == S.MStep.done{[af.a(k)], Wa.Wasm.Memory{af.need(k, len), lim, S.Drop(1n, gs), B}} : S.MStep}:
  +M2 = {Wa.Wasm.Memory{af.need(k, len), lim, S.Drop(1n, gs), B} : Wa.Wasm.Memory}
  +C5 = Q.Cfg([Wa.Wasm.Instr.br_if{1}], [af.LG(k), af.LB()], 1n, [Bool.to_u32(U32.is_eq(p, 4294967295))], af.L2(k, len), [], M2)
  S.steps.then(2n, 7n, ts, fns, af.C4(k, len, p, lim, gs, B), C5, S.MStep.done{[af.a(k)], M2}, {==},
    %Equal.sym(Bool, U32.is_eq(p, 4294967295), False{}, hp) :
      {S.msteps(7n, ts, fns, Q.Cfg([Wa.Wasm.Instr.br_if{1}], [af.LG(k), af.LB()], 1n, [Bool.to_u32(_)], af.L2(k, len), [], M2)) ==
        S.MStep.done{[af.a(k)], M2} : S.MStep}
    {==})

# the memory lacks the pages: the run to memory.grow
def af.q3(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, e2: {U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool},
  e3: {U32.is_le(af.need(k, len), p) == False{} : Bool}) ->
  {S.msteps(31n, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
    Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(af.need(k, len), p)], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B}) : S.MStep}:
  +mm = {Wa.Wasm.Memory{p, lim, gs, B} : Wa.Wasm.Memory}
  +v = Bool.to_u32(U32.is_le(af.need(k, len), p))
  +C4 = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, af.G1()}, [af.LG(k), af.LB()], 1n, [v], af.L2(k, len), [], mm)
  +C5 = Q.Cfg(af.G1(), [af.LG(k), af.LB()], 1n, [], af.L2(k, len), [], mm)
  +C6 = Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(af.need(k, len), p)], af.L2(k, len), [], mm)
  S.steps.then(27n, 4n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}, C4, C6, af.q2(ts, fns, k, len, p, lim, gs, B, e1, e2),
    S.steps.then(1n, 3n, ts, fns, C4, C5, C6, af.br.no(ts, fns, v, af.tz.f(U32.is_le(af.need(k, len), p), e3), af.G1(), [af.LG(k), af.LB()], af.L2(k, len), mm),
      af.s4(ts, fns, k, len, p, lim, gs, B)))

def af.p4(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, e2: {U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool},
  +e3: {U32.is_le(af.need(k, len), p) == False{} : Bool}, +e4: {U32.is_le(af.need(k, len), lim) == True{} : Bool},
  +hp: {U32.is_eq(p, 4294967295) == False{} : Bool}, +hgr: {Wa.Wasm.grants(gs) == True{} : Bool}) ->
  {S.msteps(41n, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
    S.MStep.done{[af.a(k)], Wa.Wasm.Memory{af.need(k, len), lim, S.Drop(1n, gs), B}} : S.MStep}:
  +nd = af.need(k, len)
  +hge = af.ge.of(nd, p, N.weaken(U32.to_nat(p), U32.to_nat(nd), af.nle.u32(nd, p, e3)))
  +C6 = Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(nd, p)], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B})
  S.steps.then(31n, 10n, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}, C6,
    S.MStep.done{[af.a(k)], Wa.Wasm.Memory{nd, lim, S.Drop(1n, gs), B}}, af.q3(ts, fns, k, len, p, lim, gs, B, e1, e2, e3),
    S.steps.then(1n, 9n, ts, fns, C6, af.C4(k, len, p, lim, gs, B), S.MStep.done{[af.a(k)], Wa.Wasm.Memory{nd, lim, S.Drop(1n, gs), B}},
      af.grow(ts, fns, k, len, p, lim, gs, B, e4, hge, hgr), af.tail(ts, fns, k, len, p, lim, gs, B, hp)))

# the same allocation, with its grow refused: -1 after taking the answer
def af.p4r(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, e2: {U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool},
  +e3: {U32.is_le(af.need(k, len), p) == False{} : Bool}, +e4: {U32.is_le(af.need(k, len), lim) == True{} : Bool},
  +hgr: {Wa.Wasm.grants(gs) == False{} : Bool}) ->
  {S.msteps(37n, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
    S.MStep.done{[4294967295], Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}} : S.MStep}:
  +nd = af.need(k, len)
  +hge = af.ge.of(nd, p, N.weaken(U32.to_nat(p), U32.to_nat(nd), af.nle.u32(nd, p, e3)))
  +C6 = Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(nd, p)], af.L2(k, len), [], Wa.Wasm.Memory{p, lim, gs, B})
  +C7 = Q.Cfg([Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}], [af.LG(k), af.LB()], 1n, [4294967295], af.L2(k, len),
    [], Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B})
  S.steps.then(31n, 6n, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}, C6,
    S.MStep.done{[4294967295], Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}}, af.q3(ts, fns, k, len, p, lim, gs, B, e1, e2, e3),
    S.steps.then(1n, 5n, ts, fns, C6, C7, S.MStep.done{[4294967295], Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}},
      af.refused(ts, fns, k, len, p, lim, gs, B, e4, hge, hgr), {==}))

def af.p5(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, e2: {U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool},
  e3: {U32.is_le(af.need(k, len), p) == False{} : Bool}, +e4: {U32.is_le(af.need(k, len), lim) == False{} : Bool}) ->
  {S.msteps(37n, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
    S.MStep.done{[4294967295], Wa.Wasm.Memory{p, lim, gs, B}} : S.MStep}:
  +mm = {Wa.Wasm.Memory{p, lim, gs, B} : Wa.Wasm.Memory}
  +C6 = Q.Cfg([Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}],
      [af.LG(k), af.LB()], 1n, [U32.sub(af.need(k, len), p)], af.L2(k, len), [], mm)
  +C7 = Q.Cfg([Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}], [af.LG(k), af.LB()], 1n, [4294967295], af.L2(k, len), [], mm)
  S.steps.then(31n, 6n, ts, fns, S.MStep.next{[af.fr0(k, len)], mm}, C6, S.MStep.done{[4294967295], mm}, af.q3(ts, fns, k, len, p, lim, gs, B, e1, e2, e3),
    S.steps.then(1n, 5n, ts, fns, C6, C7, S.MStep.done{[4294967295], mm}, af.nogrow(ts, fns, k, len, p, lim, gs, B, e4), {==}))

# The cases
# ---------

# what alloc's tests passed, when it gives the pages p2
def AFF(+k: U32, +len: U32, +p2: U32, +lim: U32) -> Data:
  S.P2({U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, S.P2({U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool},
    S.P2({U32.is_le(af.need(k, len), p2) == True{} : Bool}, {U32.is_le(p2, lim) == True{} : Bool})))

def le.self.rel(c: Cmp, +x: Nat, r: N.Rel(c, x, x)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({True{} == True{} : Bool}, N.not_succ_le(x, r))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, r))

def le.self(+x: U32) -> {U32.is_le(x, x) == True{} : Bool}:
  le.self.rel(U32.cmp(x, x), U32.to_nat(x), N.U32.rel(x, x))

# an exact run of alloc's body; a successful grow leaves its answer taken
def AFX(r: Maybe<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) -> Data:
  match r:
    case None{}:
      S.EX(N2 => S.P2({S.msteps(N2, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
        S.MStep.done{[4294967295], Wa.Wasm.Memory{p, lim, gs, B}} : S.MStep}, N.Le(N2, 41n)))
    case Some{+p2}:
      S.EX(N2 => S.EX(k0 => S.P2(S.P2({S.msteps(N2, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
        S.MStep.done{[af.a(k)], Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), B}} : S.MStep}, N.Le(N2, 41n)), AFF(k, len, p2, lim))))

# a grow refused by the engine: -1, with the refusing answer's index
def AFR(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) -> Data:
  S.EX(N2 => S.EX(k0 => S.P2({List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>}, S.P2(
    {S.msteps(N2, ts, fns, S.MStep.next{[af.fr0(k, len)], Wa.Wasm.Memory{p, lim, gs, B}}) ==
      S.MStep.done{[4294967295], Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}} : S.MStep}, N.Le(N2, 41n)))))

# the run of alloc's body, exact or stopped by a refused grow
def AFS(r: Maybe<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) -> Data:
  S.OR(AFX(r, ts, fns, k, len, p, lim, gs, B), AFR(ts, fns, k, len, p, lim, gs, B))

def af.k4(b4: Bool, gr: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, +e2: {U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool},
  +e3: {U32.is_le(af.need(k, len), p) == False{} : Bool}, +e4: {U32.is_le(af.need(k, len), lim) == b4 : Bool},
  +hp: {U32.is_eq(p, 4294967295) == False{} : Bool}, +hgr: {Wa.Wasm.grants(gs) == gr : Bool}) ->
  AFS(Cr.Cir.alloc.grow(False{}, b4, p, af.need(k, len)), ts, fns, k, len, p, lim, gs, B):
  match b4 gr:
    case False{} _:
      Inl{(37n, (af.p5(ts, fns, k, len, p, lim, gs, B, e1, e2, e3, e4), Unit{}))}
    case True{} True{}:
      Inl{(41n, (1n, ((af.p4(ts, fns, k, len, p, lim, gs, B, e1, e2, e3, e4, hp, hgr), Unit{}), (e1, (e2, (le.self(af.need(k, len)), e4))))))}
    case True{} False{}:
      Inr{(37n, (0n, (S.grants.false(gs, hgr),
        (af.p4r(ts, fns, k, len, p, lim, gs, B, e1, e2, e3, e4, hgr), Unit{}))))}

def af.k3(b3: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, +e2: {U32.is_gt(af.E(k, len), 4294967280) == False{} : Bool},
  +e3: {U32.is_le(af.need(k, len), p) == b3 : Bool}, +hp: {U32.is_eq(p, 4294967295) == False{} : Bool},
  +hpl: {U32.is_le(p, lim) == True{} : Bool}) ->
  AFS(Cr.Cir.alloc.grow(b3, U32.is_le(af.need(k, len), lim), p, af.need(k, len)), ts, fns, k, len, p, lim, gs, B):
  match b3:
    case True{}:
      Inl{(33n, (0n, ((af.p3(ts, fns, k, len, p, lim, gs, B, e1, e2, e3), Unit{}), (e1, (e2, (e3, hpl))))))}
    case False{}:
      af.k4(U32.is_le(af.need(k, len), lim), Wa.Wasm.grants(gs), ts, fns, k, len, p, lim, gs, B, e1, e2, e3, {==}, hp, {==})

def af.k2(b2: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +e1: {U32.is_lt(af.E(k, len), af.a(k)) == False{} : Bool}, +e2: {U32.is_gt(af.E(k, len), 4294967280) == b2 : Bool},
  +hp: {U32.is_eq(p, 4294967295) == False{} : Bool}, +hpl: {U32.is_le(p, lim) == True{} : Bool}) ->
  AFS(Cr.Cir.alloc.end(Bool.or(False{}, b2), af.E(k, len), p, lim), ts, fns, k, len, p, lim, gs, B):
  match b2:
    case True{}:
      Inl{(17n, (af.p2(ts, fns, k, len, Wa.Wasm.Memory{p, lim, gs, B}, e1, e2), Unit{}))}
    case False{}:
      %af.inc.add1(U32.shrn(U32.sub(af.E(k, len), 1), 16n)) :
        AFS(Cr.Cir.alloc.grow(U32.is_le(_, p), U32.is_le(_, lim), p, _), ts, fns, k, len, p, lim, gs, B)
      af.k3(U32.is_le(af.need(k, len), p), ts, fns, k, len, p, lim, gs, B, e1, e2, {==}, hp, hpl)

def af.k1(b1: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +e1: {U32.is_lt(af.E(k, len), af.a(k)) == b1 : Bool}, +hp: {U32.is_eq(p, 4294967295) == False{} : Bool},
  +hpl: {U32.is_le(p, lim) == True{} : Bool}) ->
  AFS(Cr.Cir.alloc.end(Bool.or(b1, U32.is_gt(af.E(k, len), 4294967280)), af.E(k, len), p, lim), ts, fns, k, len, p, lim, gs, B):
  match b1:
    case True{}:
      Inl{(13n, (af.p1(ts, fns, k, len, Wa.Wasm.Memory{p, lim, gs, B}, e1), Unit{}))}
    case False{}:
      af.k2(U32.is_gt(af.E(k, len), 4294967280), ts, fns, k, len, p, lim, gs, B, e1, {==}, hp, hpl)

def af.steps(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +hp: {U32.is_eq(p, 4294967295) == False{} : Bool}, +hpl: {U32.is_le(p, lim) == True{} : Bool}) ->
  AFS(Cr.Cir.alloc.pages(k, len, p, lim), ts, fns, k, len, p, lim, gs, B):
  af.k1(U32.is_lt(af.E(k, len), af.a(k)), ts, fns, k, len, p, lim, gs, B, {==}, hp, hpl)

# The call
# --------

def af.bnd(c: Wa.Wasm.Call, -rs: List<&2, U32>, -mm: Wa.Wasm.Memory, +N2: Nat, hN: N.Le(N2, 41n),
  q: S.EX(j => S.P2({c == Wa.Wasm.Call.done{rs, mm, j} : Wa.Wasm.Call}, N.Le(j, N2)))) ->
  S.EX(j => S.P2({c == Wa.Wasm.Call.done{rs, mm, j} : Wa.Wasm.Call}, N.Le(j, 41n))):
  (+j, r1) = q
  (ec, hj) = r1
  (j, (ec, N.le_trans(j, N2, 41n, hj, hN)))

# alloc's call, from a run of at most 41 steps that gives r in the memory M1
def af.done(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +k: U32, +len: U32, +M0: Wa.Wasm.Memory, +r: U32, +M1: Wa.Wasm.Memory,
  +F: Nat, hF: N.Le(41n, F), +N2: Nat,
  h2: S.P2({S.msteps(N2, ts, fns, S.MStep.next{[af.fr0(k, len)], M0}) == S.MStep.done{[r], M1} : S.MStep}, N.Le(N2, 41n))) ->
  S.EX(j => S.P2({Wa.Wasm.call(F, ts, fns, 1n, Cr.Cir.alloc(k), [len], M0) == Wa.Wasm.Call.done{[r], M1, j} : Wa.Wasm.Call}, N.Le(j, 41n))):
  (e, +hN) = h2
  af.bnd(Wa.Wasm.call(F, ts, fns, 1n, Cr.Cir.alloc(k), [len], M0), [r], M1, N2, hN,
    S.run.call(N2, F, ts, fns, [af.fr0(k, len)], M0, [r], M1, e, N.le_trans(N2, 41n, F, hN, hF)))
