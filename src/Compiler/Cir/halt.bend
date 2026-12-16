# compiler: the proofs of halt.no_result, halt.in_subset and halt.oom
# ===================================================================
#
# Compiler.halt(s) is a small module: alloc, then run, whose first loop
# counts next from 1 until 20 × next >= a + n, then sets the status to s.
#
# Decoding (H.decoded): for any s, the bytes of s are those of
# Wasm.encode.sleb(s), at most 5 (H.len_go); the decoder reads the module's
# sections up to run's code (H.E1, by cases on those few bytes), and reads the
# i32.const of s with the round trip of leb_round_trip.bend (H.go_const); so the
# module decodes to H.mod(s, False), when s is not 0.
#
# halt.no_result and halt.in_subset: every run of run gives [s], traps or
# runs out of fuel (H.loop, by induction on a bound of the fuel; H.ext steps
# a call), so the host never reads a result, and never finds the module
# outside the subset.
#
# halt.oom: with the fuel 64 + 10 + 16 × (n + 1) + 18, alloc gives -1 or the
# input's address 20 with room for it (H.A.al1 to H.A.al5, by the cases of
# its branches and of the engine's answer to its grow, on any engine, so
# that one fuel holds for all of the engine's answers), and
# the first loop ends (H.loopO): a round that goes on has
# 20 × next < a + n <= 2^32 - 16 = 20 × 214748364, so next < 214748364 and
# 20 × (next + 1) is exact. The arithmetic of words is over n bits, so that
# no proof computes 2^32.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../impl.bend as C
import ./leb_round_trip.bend as L
import ../need_big.bend as PN
import ./module_round_trip.bend as MR
import ../img_small.bend as G

# The module
# ----------

# run's body before the halt's code: initialize status, mem[8] = 0, mem[12] = next
def H.pre() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.const(2), Cr.Cir.i.set(Cr.Cir.l.status()),
    Cr.Cir.i.const(0), Cr.Cir.i.const(0), Wa.Wasm.Instr.store{8},
    Cr.Cir.i.get(0), Cr.Cir.i.get(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Cr.Cir.i.const(15), Cr.Cir.i.op(Wa.Wasm.Op.add{}),
    Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shr_u{}), Cr.Cir.i.set(Cr.Cir.l.next()),
    Cr.Cir.i.const(0), Cr.Cir.i.get(Cr.Cir.l.next()), Wa.Wasm.Instr.store{12}]

# the 5 core types of a module of Cir.module
def H.TS() -> List<&2, Wa.Wasm.Type>:
  [Wa.Wasm.Type{1n, 1n}, Wa.Wasm.Type{2n, 1n}, Wa.Wasm.Type{0n, 1n}, Wa.Wasm.Type{4n, 1n}, Wa.Wasm.Type{1n, 0n}]

# run's body, with the halt's result code chosen by z (U32.is_zero(s))
def H.body(+s: U32, z: Bool) -> List<&2, Wa.Wasm.Instr>:
  List.append(&2, Wa.Wasm.Instr, H.pre(), [
    Cr.Cir.i.block([Cr.Cir.i.block(Con{Cr.Cir.i.const(s), Con{Cr.Cir.i.set(Cr.Cir.l.status()),
      List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(z), [Wa.Wasm.Instr.br{U32.from_nat(1n)}])}})]),
    Cr.Cir.i.get(Cr.Cir.l.status())])

def H.FS(+s: U32, z: Bool) -> List<&2, Wa.Wasm.Func>:
  [Cr.Cir.alloc(0), Wa.Wasm.Func{1, 6n, H.body(s, z)}, Cr.Cir.fn.alloc(), Cr.Cir.fn.make(), Cr.Cir.fn.release()]

def H.mod(+s: U32, z: Bool) -> Wa.Wasm.Module:
  Wa.Wasm.Module{
    H.TS(),
    H.FS(s, z),
    Some{Wa.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(0))}},
    [Wa.Wasm.Export.memory{Wa.Wasm.name.memory()}, Wa.Wasm.Export.func{Wa.Wasm.name.alloc(), 0},
     Wa.Wasm.Export.func{Wa.Wasm.name.run(), 1}],
    Some{Wa.Wasm.Segment{16, []}}}

# Decoding
# --------

# 2^12 is at most M, when 1 + M = 2^32
def H.lo4096(+MX: U32, vM: {1n+U32.to_nat(MX) == PN.D(32n, 1n) : Nat}) -> PN.Le(PN.D(12n, 1n), U32.to_nat(MX)):
  PN.le_trans(PN.D(12n, 1n), PN.D(31n, 1n), U32.to_nat(MX),
    PN.le_rw_r(PN.D(12n, 1n), PN.D(12n, PN.D(19n, 1n)), PN.D(31n, 1n), PN.D_add(12n, 19n, 31n, 1n, {==}),
      MR.D_mono(12n, 1n, PN.D(19n, 1n), G.D_ge(19n, 1n))),
    MR.le.pow(31n, U32.to_nat(MX), vM))

# the code section of the module that halts with s, not 0, has fewer than
# 2^12 bytes: its instructions do not depend on s, whose bytes are at most 5
def H.size(+s: U32, +ez: {U32.is_zero(s) == False{} : Bool}, +MX: U32, vM: {1n+U32.to_nat(MX) == PN.D(32n, 1n) : Nat}) ->
  PN.Le(1n+List.length(&2, Word(8n), Cr.Wasm.encode.codes(MR.mod.with.fs(Cr.Cir.Stmt.halt{s}, 0n, [], Cr.Wasm.encode.len(Cr.Cir.Cell, [])))), U32.to_nat(MX)):
  +fs0 = H.FS(s, False{})
  +X = List.length(&2, Word(8n), Cr.Wasm.encode.codes(fs0))
  +B = MR.codes.bound(fs0)
  +er = {{==} : {Cr.Cir.run(Cr.Cir.Stmt.halt{s}, 0n, Cr.Wasm.encode.len(Cr.Cir.Cell, [])) == Wa.Wasm.Func{1, 6n, H.body(s, U32.is_zero(s))} : Wa.Wasm.Func}}
  %Equal.sym(Wa.Wasm.Func, Cr.Cir.run(Cr.Cir.Stmt.halt{s}, 0n, Cr.Wasm.encode.len(Cr.Cir.Cell, [])), Wa.Wasm.Func{1, 6n, H.body(s, U32.is_zero(s))}, er) :
    PN.Le(1n+List.length(&2, Word(8n), Cr.Wasm.encode.codes([Cr.Cir.alloc(0), _, Cr.Cir.fn.alloc(), Cr.Cir.fn.make(), Cr.Cir.fn.release()])), U32.to_nat(MX))
  %Equal.sym(Bool, U32.is_zero(s), False{}, ez) :
    PN.Le(1n+List.length(&2, Word(8n), Cr.Wasm.encode.codes(H.FS(s, _))), U32.to_nat(MX))
  PN.le_trans(1n+X, PN.D(12n, 1n), U32.to_nat(MX),
    PN.le_trans(1n+X, 1n+B, PN.D(12n, 1n), MR.codes.list.len(fs0), Unit{}), H.lo4096(MX, vM))

# the module that halts with s decodes, when s is not 0
def H.decoded(+s: U32, +ez: {U32.is_zero(s) == False{} : Bool}) ->
  {Wa.Wasm.decode.module(C.Compiler.halt(s)) == Some{H.mod(s, False{})} : Maybe<&2, Wa.Wasm.Module>}:
  +e1 = {{==} : {C.Compiler.halt(s) == Cr.Wasm.encode(Cr.Cir.module(Cr.Cir.Stmt.halt{s}, 0n, [])) : List<&2, Word(8n)>}}
  +hc = PN.le_rw_r(1n, PN.D(26n, 1n), U32.to_nat(67108864), Equal.sym(Nat, U32.to_nat(67108864), PN.D(26n, 1n), G.val_M2()), G.D_ge(26n, 1n))
  %Equal.sym(List<&2, Word(8n)>, C.Compiler.halt(s), Cr.Wasm.encode(Cr.Cir.module(Cr.Cir.Stmt.halt{s}, 0n, [])), e1) :
    {Wa.Wasm.decode.module(_) == Some{H.mod(s, False{})} : Maybe<&2, Wa.Wasm.Module>}
  %ez : {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module(Cr.Cir.Stmt.halt{s}, 0n, []))) == Some{H.mod(s, _)} : Maybe<&2, Wa.Wasm.Module>}
  MR.round.sized(Cr.Cir.Stmt.halt{s}, 0n, [], 67108864, 4294967295, 50000, G.val_M2(), MR.val_MAX(), {==}, hc, PN.toLe(6n, U32.to_nat(50000), {==}),
    H.size(s, ez, 4294967295, MR.val_MAX()))

# Running
# -------

# a call that gives the results [s], traps or runs out of fuel
def H.Good(s: U32, c: Wa.Wasm.Call) -> Type:
  match c:
    case Wa.Wasm.Call.done{rs, _, _}:
      {rs == [s] : List<&2, U32>}
    case Wa.Wasm.Call.trap{_}:
      Unit
    case Wa.Wasm.Call.not_done{}:
      Unit

def H.Good.plus(-s: U32, c: Wa.Wasm.Call, g: H.Good(s, c)) -> H.Good(s, Wa.Wasm.call.plus(c)):
  match c:
    case Wa.Wasm.Call.done{rs, m, n}:
      g
    case Wa.Wasm.Call.trap{m}:
      g
    case Wa.Wasm.Call.not_done{}:
      g

# the result of n more steps, until the function ends, traps or calls
def H.steps(n: Nat, +fs: List<&2, Wa.Wasm.Func>, st: Wa.Wasm.Step) -> Wa.Wasm.Step:
  match n:
    case 0n:
      st
    case 1n+p:
      match st:
        case Wa.Wasm.Step.next{fr, m}:
          H.steps(p, fs, Wa.Wasm.step(H.TS(), fs, fr, m))
        case Wa.Wasm.Step.call{callee, caller, m}:
          Wa.Wasm.Step.call{callee, caller, m}
        case Wa.Wasm.Step.done{rs, m}:
          Wa.Wasm.Step.done{rs, m}
        case Wa.Wasm.Step.trap{m}:
          Wa.Wasm.Step.trap{m}

# what Good asks of the run that goes on from st with the fuel F
def H.G(s: U32, +fs: List<&2, Wa.Wasm.Func>, F: Nat, st: Wa.Wasm.Step) -> Type:
  match st:
    case Wa.Wasm.Step.next{fr, m}:
      H.Good(s, Wa.Wasm.call.go(F, H.TS(), fs, [fr], m))
    case Wa.Wasm.Step.call{_, _, _}:
      Empty
    case Wa.Wasm.Step.done{rs, _}:
      {rs == [s] : List<&2, U32>}
    case Wa.Wasm.Step.trap{_}:
      Unit

def H.G.stepped(-s: U32, +fs: List<&2, Wa.Wasm.Func>, F: Nat, st: Wa.Wasm.Step, h: H.G(s, fs, F, st)) ->
  H.Good(s, Wa.Wasm.call.stepped(st, [], frs => m => Wa.Wasm.call.go(F, H.TS(), fs, frs, m))):
  match st:
    case Wa.Wasm.Step.next{fr, m}:
      H.Good.plus(s, Wa.Wasm.call.go(F, H.TS(), fs, [fr], m), h)
    case Wa.Wasm.Step.call{callee, caller, m}:
      Empty.absurd(H.Good(s, Wa.Wasm.call.plus(Wa.Wasm.call.go(F, H.TS(), fs, [callee, caller], m))), h)
    case Wa.Wasm.Step.done{rs, m}:
      h
    case Wa.Wasm.Step.trap{m}:
      h

# a run is good when it is good after n steps, with the fuel left
def H.ext(n: Nat, +fs: List<&2, Wa.Wasm.Func>, +st: Wa.Wasm.Step, +F: Nat, -s: U32, g: H.G(s, fs, Nat.sub(F, n), H.steps(n, fs, st))) -> H.G(s, fs, F, st):
  match n:
    case 0n:
      match F:
        case 0n:
          g
        case 1n+q:
          g
    case 1n+p:
      match st:
        case Wa.Wasm.Step.next{fr, m}:
          match F:
            case 0n:
              Unit{}
            case 1n+F1:
              H.G.stepped(s, fs, F1, Wa.Wasm.step(H.TS(), fs, fr, m), H.ext(p, fs, Wa.Wasm.step(H.TS(), fs, fr, m), F1, s, g))
        case Wa.Wasm.Step.call{callee, caller, m}:
          Empty.absurd(Empty, g)
        case Wa.Wasm.Step.done{rs, m}:
          g
        case Wa.Wasm.Step.trap{m}:
          g

# The function run
# ----------------

def H.rest1(+s: U32) -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(0), Cr.Cir.i.get(1), Cr.Cir.i.op(Wa.Wasm.Op.add{}), Cr.Cir.i.const(15), Cr.Cir.i.op(Wa.Wasm.Op.add{}),
    Cr.Cir.i.const(4), Cr.Cir.i.op(Wa.Wasm.Op.shr_u{}), Cr.Cir.i.set(Cr.Cir.l.next()),
    Cr.Cir.i.const(0), Cr.Cir.i.get(Cr.Cir.l.next()), Wa.Wasm.Instr.store{12},
    Cr.Cir.i.block([Cr.Cir.i.block([Cr.Cir.i.const(s), Cr.Cir.i.set(Cr.Cir.l.status()), Wa.Wasm.Instr.br{1}])]),
    Cr.Cir.i.get(Cr.Cir.l.status())]

def H.rest2(+s: U32) -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.block([Cr.Cir.i.block([Cr.Cir.i.const(s), Cr.Cir.i.set(Cr.Cir.l.status()), Wa.Wasm.Instr.br{1}])]),
    Cr.Cir.i.get(Cr.Cir.l.status())]

def H.nx(+a: U32, +k: U32) -> U32:
  U32.shrn(U32.add(U32.add(a, k), 15), 4n)

# run(a, k) after store 12 (when 0 < p)
def H.run_good.s2(+F: Nat, +s: U32, +a: U32, +k: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes,
  hp: {U32.is_lt(0, p) == True{} : Bool}) ->
  H.G(s, H.FS(s, False{}), F, Wa.Wasm.step.stored(U32.is_lt(0, p), True{}, 12, H.nx(a, k), H.rest2(s), [], 1n, [],
    [a, k, 2, H.nx(a, k), 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes})):
  %Equal.sym(Bool, U32.is_lt(0, p), True{}, hp) :
    H.G(s, H.FS(s, False{}), F, Wa.Wasm.step.stored(_, True{}, 12, H.nx(a, k), H.rest2(s), [], 1n, [],
      [a, k, 2, H.nx(a, k), 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes}))
  H.ext(7n, H.FS(s, False{}),
    Wa.Wasm.Step.next{Wa.Wasm.Frame{H.rest2(s), [], 1n, [], [a, k, 2, H.nx(a, k), 0, 0, 0, 0]},
      Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write32(bytes, 12, H.nx(a, k))}}, F, s, {==})

# run(a, k) after store 8, by cases on 0 < p
def H.run_good.s1(B: Bool, +F: Nat, +s: U32, +a: U32, +k: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes,
  +eB: {U32.is_lt(0, p) == B : Bool}) ->
  H.G(s, H.FS(s, False{}), F, Wa.Wasm.step.stored(U32.is_lt(0, p), True{}, 8, 0, H.rest1(s), [], 1n, [],
    [a, k, 2, 0, 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes})):
  match B:
    case False{}:
      %Equal.sym(Bool, U32.is_lt(0, p), False{}, eB) :
        H.G(s, H.FS(s, False{}), F, Wa.Wasm.step.stored(_, True{}, 8, 0, H.rest1(s), [], 1n, [],
          [a, k, 2, 0, 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes}))
      Unit{}
    case True{}:
      %Equal.sym(Bool, U32.is_lt(0, p), True{}, eB) :
        H.G(s, H.FS(s, False{}), F, Wa.Wasm.step.stored(_, True{}, 8, 0, H.rest1(s), [], 1n, [],
          [a, k, 2, 0, 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes}))
      +b1 = Wa.Wasm.write32(bytes, 8, 0)
      H.ext(11n, H.FS(s, False{}),
        Wa.Wasm.Step.next{Wa.Wasm.Frame{H.rest1(s), [], 1n, [], [a, k, 2, 0, 0, 0, 0, 0]}, Wa.Wasm.Memory{p, lim, gs, b1}},
        F, s, H.run_good.s2(Nat.sub(F, 11n), s, a, k, p, lim, gs, b1, eB))

# run(a, k) gives [s], traps or runs out of fuel
def H.run_good(+F: Nat, +s: U32, +a: U32, +k: U32, mem: Wa.Wasm.Memory) ->
  H.Good(s, Wa.Wasm.call(F, H.TS(), H.FS(s, False{}), 1n, Wa.Wasm.Func{1, 6n, H.body(s, False{})}, [a, k], mem)):
  match mem:
    case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
      +m0 = {Wa.Wasm.Memory{p, lim, gs, bytes} : Wa.Wasm.Memory}
      H.ext(5n, H.FS(s, False{}),
        Wa.Wasm.Step.next{Wa.Wasm.Frame{H.body(s, False{}), [], 1n, [], [a, k, 0, 0, 0, 0, 0, 0]}, m0}, F, s,
        H.run_good.s1(U32.is_lt(0, p), Nat.sub(F, 5n), s, a, k, p, lim, gs, bytes, {==}))

# The host
# --------

# not a result, and in the subset
def H.NR(x: Wa.Wasm.Outcome) -> Type:
  match x:
    case Wa.Wasm.Outcome.result{_}:
      Empty
    case Wa.Wasm.Outcome.unsupported{}:
      Empty
    case _:
      Unit

def H.nr.use(-x: Wa.Wasm.Outcome, -o: List<&2, Word(8n)>, n: H.NR(x), e: {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) -> Empty:
  %e : H.NR(_)
  n

def H.nu.use(-x: Wa.Wasm.Outcome, n: H.NR(x), e: {x == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  %e : H.NR(_)
  n

def H.nr.status(b1: Bool, b2: Bool, mem: Wa.Wasm.Memory) -> H.NR(Wa.Wasm.run.status(False{}, b1, b2, mem)):
  match b1 b2:
    case True{} _:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      Unit{}

# what run gave, when it is good
def H.nr.ran(+s: U32, ns: {U32.is_eq(s, 0) == False{} : Bool}, c: Wa.Wasm.Call, g: H.Good(s, c)) ->
  H.NR(Wa.Wasm.run.ran(Wa.Wasm.invoked(c, H.mod(s, False{})))):
  match c:
    case Wa.Wasm.Call.done{vs, mem, n}:
      %Equal.sym(List<&2, U32>, vs, [s], g) : H.NR(Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{_, mem, n}, H.mod(s, False{}))))
      %Equal.sym(Bool, U32.is_eq(s, 0), False{}, ns) : H.NR(Wa.Wasm.run.status(_, U32.is_eq(s, 1), U32.is_eq(s, 2), mem))
      H.nr.status(U32.is_eq(s, 1), U32.is_eq(s, 2), mem)
    case Wa.Wasm.Call.trap{mem}:
      Unit{}
    case Wa.Wasm.Call.not_done{}:
      Unit{}

def H.nr.written(b: Bool, +f: Nat, +s: U32, ns: {U32.is_eq(s, 0) == False{} : Bool}, +a: U32, +k: U32,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes, +i: List<&2, Word(8n)>) ->
  H.NR(Wa.Wasm.run.written(b, f, Wa.Wasm.Instance{H.mod(s, False{}), Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write.bytes(i, a, bytes)}}, a, k)):
  match b:
    case True{}:
      +mem = {Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write.bytes(i, a, bytes)} : Wa.Wasm.Memory}
      H.nr.ran(s, ns, Wa.Wasm.call(f, H.TS(), H.FS(s, False{}), 1n, Wa.Wasm.Func{1, 6n, H.body(s, False{})}, [a, k], mem), H.run_good(f, s, a, k, mem))
    case False{}:
      Unit{}

def H.nr.full(b: Bool, +f: Nat, +s: U32, ns: {U32.is_eq(s, 0) == False{} : Bool}, +a: U32, +k: U32,
  mem: Wa.Wasm.Memory, +i: List<&2, Word(8n)>) ->
  H.NR(Wa.Wasm.run.alloced.if(b, f, Wa.Wasm.Instance{H.mod(s, False{}), mem}, a, k, i)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      match mem:
        case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
          H.nr.written(Wa.Wasm.fits(p, a, k), f, s, ns, a, k, p, lim, gs, bytes, i)

# what alloc gave
def H.nr.alloced(c: Wa.Wasm.Call, +f: Nat, +s: U32, ns: {U32.is_eq(s, 0) == False{} : Bool}, +k: U32, +i: List<&2, Word(8n)>) ->
  H.NR(Wa.Wasm.run.alloced(Wa.Wasm.invoked(c, H.mod(s, False{})), f, k, i)):
  match c:
    case Wa.Wasm.Call.done{vs, mem, used}:
      match vs:
        case Nil{}:
          Unit{}
        case Con{+a, rest}:
          H.nr.full(U32.is_eq(a, 4294967295), Nat.sub(f, used), s, ns, a, k, mem, i)
    case Wa.Wasm.Call.trap{mem}:
      Unit{}
    case Wa.Wasm.Call.not_done{}:
      Unit{}

def H.nr.sized(n: Maybe<&2, U32>, +f: Nat, +s: U32, ns: {U32.is_eq(s, 0) == False{} : Bool}, +mem: Wa.Wasm.Memory, +i: List<&2, Word(8n)>) ->
  H.NR(Wa.Wasm.run.sized(n, f, Wa.Wasm.Instance{H.mod(s, False{}), mem}, i)):
  match n:
    case None{}:
      Unit{}
    case Some{+k}:
      H.nr.alloced(Wa.Wasm.call(f, H.TS(), H.FS(s, False{}), 1n, Cr.Cir.alloc(0), [k], mem), f, s, ns, k, i)

def H.nr.mem(b: Bool, +f: Nat, +s: U32, ns: {U32.is_eq(s, 0) == False{} : Bool}, +m: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>) ->
  H.NR(Wa.Wasm.run.made(f, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(b, Wa.Wasm.Memory{1, Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{16, []}}, H.mod(s, False{})), i)):
  match b:
    case True{}:
      H.nr.sized(Wa.Wasm.length32(i), f, s, ns, Wa.Wasm.Memory{1, Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}, i)
    case False{}:
      Unit{}

# the bytes w, which decode to the module that halts at once with s, not 0, give
# no result, on any engine; w is a variable, so that no check unfolds the bytes
# of Compiler.halt(s)
def H.nr.run.of(+f: Nat, +s: U32, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  ns: {U32.is_eq(s, 0) == False{} : Bool},
  d: {Wa.Wasm.decode.module(w) == Some{H.mod(s, False{})} : Maybe<&2, Wa.Wasm.Module>}) ->
  H.NR(Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs})):
  %Equal.sym(Maybe<&2, Wa.Wasm.Module>, Wa.Wasm.decode.module(w), Some{H.mod(s, False{})}, d) :
    H.NR(Wa.Wasm.run.made(f, Wa.Wasm.instantiate.decoded(_, m, gs), i))
  H.nr.mem(U32.is_le(1, m), f, s, ns, m, gs, i)

# the module that halts at once with s, not 0, gives no result, on any
# engine
def H.nr.run(+f: Nat, +s: U32, +i: List<&2, Word(8n)>, eng: Wa.Wasm.Engine, +ns: {U32.is_eq(s, 0) == False{} : Bool}) ->
  H.NR(Wa.Wasm.run(f, C.Compiler.halt(s), i, eng)):
  match eng:
    case Wa.Wasm.Engine{+m, +gs}:
      H.nr.run.of(f, s, C.Compiler.halt(s), i, m, gs, ns, H.decoded(s, ns))

# The lemmas
# ----------

# a module that halts at once with a status other than 0 gives no result
def halt.no_result.proof(
  +f: Nat, +s: U32, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +o: List<&2, Word(8n)>,
  ns: {U32.is_eq(s, 0) == False{} : Bool},
  e: {Wa.Wasm.run(f, C.Compiler.halt(s), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> Empty:
  H.nr.use(Wa.Wasm.run(f, C.Compiler.halt(s), i, eng), o, H.nr.run(f, s, i, eng, ns), e)

# a module that halts at once with a status other than 0 is in the subset
def halt.in_subset.proof(
  +f: Nat, +s: U32, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine,
  ns: {U32.is_eq(s, 0) == False{} : Bool},
  e: {Wa.Wasm.run(f, C.Compiler.halt(s), i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}
) -> Empty:
  H.nu.use(Wa.Wasm.run(f, C.Compiler.halt(s), i, eng), H.nr.run(f, s, i, eng, ns), e)

# Arithmetic of words
# -------------------
#
# Every lemma here is over words of any n bits, so that its proof computes
# only with variables; 2^32 never unfolds.

def H.bn(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

# 2^n
def H.W(n: Nat) -> Nat:
  PN.D(n, H.bn(True{}))

# a word is below 2^n
def H.bound(+n: Nat, w: Word(n)) -> PN.Le(1n+Word.to_nat(n, w), H.W(n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          PN.weaken(1n+Nat.double(Word.to_nat(p, t)), Nat.double(H.W(p)),
            PN.double_mono(1n+Word.to_nat(p, t), H.W(p), H.bound(p, t)))
        case WCon{True{}, +t}:
          PN.double_mono(1n+Word.to_nat(p, t), H.W(p), H.bound(p, t))

# the carry of a full adder
def H.carry(a: Bool, +b: Bool, +c: Bool) -> Bool:
  match a:
    case False{}:
      Bool.and(b, c)
    case True{}:
      Bool.or(b, c)

# the carry out of Word.adc(n, a, b, False, c)
def H.cout(n: Nat, a: Word(n), b: Word(n), c: Bool) -> Bool:
  match n:
    case 0n:
      c
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          H.cout(p, at, bt, H.carry(ab, bb, c))

# 2x + 2y = 2(x + y)
def H.dd(+x: Nat, +y: Nat) -> {Nat.add(Nat.double(x), Nat.double(y)) == Nat.double(Nat.add(x, y)) : Nat}:
  Equal.sym(Nat, Nat.double(Nat.add(x, y)), Nat.add(Nat.double(x), Nat.double(y)), PN.double_add(x, y))

# x + (b + y) = b + (x + y), for a bit b
def H.add_bit(+x: Nat, b: Bool, +y: Nat) -> {Nat.add(x, Nat.add(H.bn(b), y)) == Nat.add(H.bn(b), Nat.add(x, y)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      PN.add_succ_r(x, y)

def H.adc.l(+s: Bool, +S: Nat, +Dp: Nat, +k: Bool, +A: Nat, +B: Nat,
  ih: {Nat.add(S, Dp) == Nat.add(H.bn(k), Nat.add(A, B)) : Nat}) ->
  {Nat.add(H.bn(s), Nat.add(Nat.double(S), Nat.double(Dp))) == Nat.add(H.bn(s), Nat.double(Nat.add(H.bn(k), Nat.add(A, B)))) : Nat}:
  %ih : {Nat.add(H.bn(s), Nat.add(Nat.double(S), Nat.double(Dp))) == Nat.add(H.bn(s), Nat.double(_)) : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(H.bn(s), z), Nat.add(Nat.double(S), Nat.double(Dp)), Nat.double(Nat.add(S, Dp)), H.dd(S, Dp))

def H.adc.r(+c: Bool, +ab: Bool, +bb: Bool, +A: Nat, +B: Nat) ->
  {Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))) ==
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), Nat.double(Nat.add(A, B))))) : Nat}:
  %H.dd(A, B) : {Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))) ==
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), _))) : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(H.bn(c), Nat.add(H.bn(ab), z)),
    Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))), Nat.add(H.bn(bb), Nat.add(Nat.double(A), Nat.double(B))),
    H.add_bit(Nat.double(A), bb, Nat.double(B)))

# one bit of an addition: s + 2k = a + b + c
def H.adc.fin(+s: Bool, +k: Bool, +c: Bool, +ab: Bool, +bb: Bool, +S: Nat, +Dp: Nat, +A: Nat, +B: Nat,
  ih: {Nat.add(S, Dp) == Nat.add(H.bn(k), Nat.add(A, B)) : Nat},
  mid: {Nat.add(H.bn(s), Nat.double(Nat.add(H.bn(k), Nat.add(A, B)))) ==
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), Nat.double(Nat.add(A, B))))) : Nat}) ->
  {Nat.add(H.bn(s), Nat.add(Nat.double(S), Nat.double(Dp))) ==
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))) : Nat}:
  Equal.trans(Nat, Nat.add(H.bn(s), Nat.add(Nat.double(S), Nat.double(Dp))),
    Nat.add(H.bn(s), Nat.double(Nat.add(H.bn(k), Nat.add(A, B)))),
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))),
    H.adc.l(s, S, Dp, k, A, B, ih),
    Equal.trans(Nat, Nat.add(H.bn(s), Nat.double(Nat.add(H.bn(k), Nat.add(A, B)))),
      Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), Nat.double(Nat.add(A, B))))),
      Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))),
      mid, Equal.sym(Nat, Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))),
        Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), Nat.double(Nat.add(A, B))))), H.adc.r(c, ab, bb, A, B))))

# the value of an addition, with its carry out
def H.adc(+n: Nat, +a: Word(n), +b: Word(n), +c: Bool) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), PN.D(n, H.bn(H.cout(n, a, b, c)))) ==
    Nat.add(H.bn(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}:
  match n:
    case 0n:
      match c:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+p:
      match a b c:
        case WCon{False{}, +at} WCon{False{}, +bt} False{}:
          H.adc.fin(False{}, False{}, False{}, False{}, False{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})),
            PN.D(p, H.bn(H.cout(p, at, bt, False{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, False{}), {==})
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          H.adc.fin(True{}, False{}, True{}, False{}, False{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})),
            PN.D(p, H.bn(H.cout(p, at, bt, False{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, False{}), {==})
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          H.adc.fin(True{}, False{}, False{}, False{}, True{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})),
            PN.D(p, H.bn(H.cout(p, at, bt, False{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, False{}), {==})
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          H.adc.fin(False{}, True{}, True{}, False{}, True{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})),
            PN.D(p, H.bn(H.cout(p, at, bt, True{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, True{}), {==})
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          H.adc.fin(True{}, False{}, False{}, True{}, False{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})),
            PN.D(p, H.bn(H.cout(p, at, bt, False{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, False{}), {==})
        case WCon{True{}, +at} WCon{False{}, +bt} True{}:
          H.adc.fin(False{}, True{}, True{}, True{}, False{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})),
            PN.D(p, H.bn(H.cout(p, at, bt, True{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, True{}), {==})
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          H.adc.fin(False{}, True{}, False{}, True{}, True{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})),
            PN.D(p, H.bn(H.cout(p, at, bt, True{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, True{}), {==})
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          H.adc.fin(True{}, True{}, True{}, True{}, True{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})),
            PN.D(p, H.bn(H.cout(p, at, bt, True{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, True{}), {==})

# 2^n × 0 = 0
def H.D0(n: Nat) -> {PN.D(n, 0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %H.D0(p) : {Nat.double(PN.D(p, 0n)) == Nat.double(_) : Nat}
      {==}

def H.noc.z(+n: Nat, +V: Nat) -> {V == Nat.add(V, PN.D(n, 0n)) : Nat}:
  %Equal.sym(Nat, PN.D(n, 0n), 0n, H.D0(n)) : {V == Nat.add(V, _) : Nat}
  Equal.sym(Nat, Nat.add(V, 0n), V, PN.add_zero(V))

# a sum below 2^n has no carry out
def H.noc(o: Bool, +n: Nat, +V: Nat, +X: Nat, e: {Nat.add(V, PN.D(n, H.bn(o))) == X : Nat}, h: PN.Le(1n+X, H.W(n))) ->
  {V == X : Nat}:
  match o:
    case False{}:
      Equal.trans(Nat, V, Nat.add(V, PN.D(n, 0n)), X, H.noc.z(n, V), e)
    case True{}:
      +W = H.W(n)
      Empty.absurd({V == X : Nat}, PN.not_succ_le(W,
        PN.le_trans(1n+W, 1n+Nat.add(V, W), W, PN.le_add_l(V, W),
          PN.le_rw_l(1n+X, 1n+Nat.add(V, W), W, Equal.sym(Nat, 1n+Nat.add(V, W), 1n+X,
            Equal.cong(Nat, Nat, z => 1n+z, Nat.add(V, W), X, e)), h))))

# an addition below 2^n is exact
def H.add_ex(+n: Nat, +a: Word(n), +b: Word(n), h: PN.Le(1n+Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), H.W(n))) ->
  {Word.to_nat(n, Word.add(n, a, b)) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  H.noc(H.cout(n, a, b, False{}), n, Word.to_nat(n, Word.add(n, a, b)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)),
    H.adc(n, a, b, False{}), h)

# an addition is at most the sum
def H.add_le(+n: Nat, +a: Word(n), +b: Word(n)) ->
  PN.Le(Word.to_nat(n, Word.add(n, a, b)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))):
  +V = Word.to_nat(n, Word.add(n, a, b))
  +Dc = PN.D(n, H.bn(H.cout(n, a, b, False{})))
  PN.le_rw_r(V, Nat.add(V, Dc), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), H.adc(n, a, b, False{}), PN.le_add_r(V, Dc))

# the bit that a shift left pushes out of the top
def H.pout(n: Nat, c: Bool, w: Word(n)) -> Bool:
  match n:
    case 0n:
      c
    case 1n+p:
      match w:
        case WCon{b, t}:
          H.pout(p, b, t)

def H.sout(n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          H.pout(p, b, t)

def H.put.fin(+c: Bool, +b: Bool, +Pv: Nat, +Dp: Nat, +T: Nat,
  ih: {Nat.add(Pv, Dp) == Nat.add(H.bn(b), Nat.double(T)) : Nat}) ->
  {Nat.add(H.bn(c), Nat.add(Nat.double(Pv), Nat.double(Dp))) == Nat.add(H.bn(c), Nat.double(Nat.add(H.bn(b), Nat.double(T)))) : Nat}:
  %ih : {Nat.add(H.bn(c), Nat.add(Nat.double(Pv), Nat.double(Dp))) == Nat.add(H.bn(c), Nat.double(_)) : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(H.bn(c), z), Nat.add(Nat.double(Pv), Nat.double(Dp)), Nat.double(Nat.add(Pv, Dp)), H.dd(Pv, Dp))

# the value of a shift with c in at the bottom, with the bit out at the top
def H.put(+n: Nat, +c: Bool, +w: Word(n)) ->
  {Nat.add(Word.to_nat(n, Word.shl.put(n, c, w)), PN.D(n, H.bn(H.pout(n, c, w)))) == Nat.add(H.bn(c), Nat.double(Word.to_nat(n, w))) : Nat}:
  match n:
    case 0n:
      match c:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+p:
      match c w:
        case False{} WCon{False{}, +t}:
          H.put.fin(False{}, False{}, Word.to_nat(p, Word.shl.put(p, False{}, t)), PN.D(p, H.bn(H.pout(p, False{}, t))), Word.to_nat(p, t), H.put(p, False{}, t))
        case False{} WCon{True{}, +t}:
          H.put.fin(False{}, True{}, Word.to_nat(p, Word.shl.put(p, True{}, t)), PN.D(p, H.bn(H.pout(p, True{}, t))), Word.to_nat(p, t), H.put(p, True{}, t))
        case True{} WCon{False{}, +t}:
          H.put.fin(True{}, False{}, Word.to_nat(p, Word.shl.put(p, False{}, t)), PN.D(p, H.bn(H.pout(p, False{}, t))), Word.to_nat(p, t), H.put(p, False{}, t))
        case True{} WCon{True{}, +t}:
          H.put.fin(True{}, True{}, Word.to_nat(p, Word.shl.put(p, True{}, t)), PN.D(p, H.bn(H.pout(p, True{}, t))), Word.to_nat(p, t), H.put(p, True{}, t))

# the value of a shift left, with the bit out at the top
def H.shl(+n: Nat, +w: Word(n)) ->
  {Nat.add(Word.to_nat(n, Word.shl(n, w)), PN.D(n, H.bn(H.sout(n, w)))) == Nat.double(Word.to_nat(n, w)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          H.put.fin(False{}, False{}, Word.to_nat(p, Word.shl.put(p, False{}, t)), PN.D(p, H.bn(H.pout(p, False{}, t))), Word.to_nat(p, t), H.put(p, False{}, t))
        case WCon{True{}, +t}:
          H.put.fin(False{}, True{}, Word.to_nat(p, Word.shl.put(p, True{}, t)), PN.D(p, H.bn(H.pout(p, True{}, t))), Word.to_nat(p, t), H.put(p, True{}, t))

# a shift left below 2^n is exact
def H.shl_ex(+n: Nat, +w: Word(n), h: PN.Le(1n+Nat.double(Word.to_nat(n, w)), H.W(n))) ->
  {Word.to_nat(n, Word.shl(n, w)) == Nat.double(Word.to_nat(n, w)) : Nat}:
  H.noc(H.sout(n, w), n, Word.to_nat(n, Word.shl(n, w)), Nat.double(Word.to_nat(n, w)), H.shl(n, w), h)

# all n bits are set (the top bit first)
def H.is_ones(n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Bool.and(H.is_ones(p, t), b)

# the word 1
def H.one(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, Word.zero(p)}

def H.and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      L.ft({False{} == True{} : Bool}, h)

def H.and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      L.ft({b == True{} : Bool}, h)

def H.and_t(a: Bool, h: {Bool.and(a, True{}) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

# adding zero with no carry
def H.z0(+n: Nat, +t: Word(n)) -> {Word.adc(n, t, Word.zero(n), False{}, False{}) == t : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{False{}, +r}:
          %H.z0(p, r) : {WCon{False{}, Word.adc(p, r, Word.zero(p), False{}, False{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, +r}:
          %H.z0(p, r) : {WCon{True{}, Word.adc(p, r, Word.zero(p), False{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}

# adding zero with a carry, to a word that is not all ones
def H.z1(+n: Nat, +t: Word(n), ok: {H.is_ones(n, t) == False{} : Bool}) ->
  {Word.to_nat(n, Word.adc(n, t, Word.zero(n), False{}, True{})) == 1n+Word.to_nat(n, t) : Nat}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          L.ft({Word.to_nat(0n, Word.adc(0n, WNil{}, Word.zero(0n), False{}, True{})) == 1n+Word.to_nat(0n, WNil{}) : Nat}, Equal.sym(Bool, True{}, False{}, ok))
    case 1n+p:
      match t:
        case WCon{False{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), False{}, False{}), r, H.z0(p, r)) :
            {Word.to_nat(1n+p, WCon{True{}, _}) == 1n+Nat.double(Word.to_nat(p, r)) : Nat}
          {==}
        case WCon{True{}, +r}:
          %Equal.sym(Nat, Word.to_nat(p, Word.adc(p, r, Word.zero(p), False{}, True{})), 1n+Word.to_nat(p, r),
            H.z1(p, r, H.and_t(H.is_ones(p, r), ok))) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, r)) : Nat}
          {==}

# adding 1 to a word that is not all ones
def H.inc(+n: Nat, +w: Word(n), ok: {H.is_ones(n, w) == False{} : Bool}) ->
  {Word.to_nat(n, Word.add(n, w, H.one(n))) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          L.ft({Word.to_nat(0n, Word.add(0n, WNil{}, H.one(0n))) == 1n+Word.to_nat(0n, WNil{}) : Nat}, Equal.sym(Bool, True{}, False{}, ok))
    case 1n+p:
      match w:
        case WCon{False{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), False{}, False{}), r, H.z0(p, r)) :
            {Word.to_nat(1n+p, WCon{True{}, _}) == 1n+Nat.double(Word.to_nat(p, r)) : Nat}
          {==}
        case WCon{True{}, +r}:
          %Equal.sym(Nat, Word.to_nat(p, Word.adc(p, r, Word.zero(p), False{}, True{})), 1n+Word.to_nat(p, r),
            H.z1(p, r, H.and_t(H.is_ones(p, r), ok))) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, r)) : Nat}
          {==}

# a word of all ones is 2^n - 1
def H.ones_val(+n: Nat, +w: Word(n), e: {H.is_ones(n, w) == True{} : Bool}) -> {1n+Word.to_nat(n, w) == H.W(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, +r}:
          L.ft({1n+Word.to_nat(1n+p, WCon{False{}, r}) == H.W(1n+p) : Nat}, H.and_r(H.is_ones(p, r), False{}, e))
        case WCon{True{}, +r}:
          %H.ones_val(p, r, H.and_l(H.is_ones(p, r), True{}, e)) :
            {2n+Nat.double(Word.to_nat(p, r)) == Nat.double(_) : Nat}
          {==}

def H.not_ones.if(b: Bool, +n: Nat, +w: Word(n), e: {H.is_ones(n, w) == b : Bool},
  h: PN.Le(2n+Word.to_nat(n, w), H.W(n))) -> {H.is_ones(n, w) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      Empty.absurd({H.is_ones(n, w) == False{} : Bool}, PN.not_succ_le(1n+Word.to_nat(n, w),
        PN.le_rw_r(2n+Word.to_nat(n, w), H.W(n), 1n+Word.to_nat(n, w),
          Equal.sym(Nat, 1n+Word.to_nat(n, w), H.W(n), H.ones_val(n, w, e)), h)))

# a word 2 below 2^n is not all ones
def H.not_ones(+n: Nat, +w: Word(n), h: PN.Le(2n+Word.to_nat(n, w), H.W(n))) -> {H.is_ones(n, w) == False{} : Bool}:
  H.not_ones.if(H.is_ones(n, w), n, w, {==}, h)

# a shift right leaves the top bit clear
def H.pad_top(+p: Nat, +t: Word(p)) -> {H.is_ones(1n+p, Word.shr.pad(p, t)) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      match t:
        case WCon{+b, +r}:
          %Equal.sym(Bool, H.is_ones(1n+q, Word.shr.pad(q, r)), False{}, H.pad_top(q, r)) : {Bool.and(_, b) == False{} : Bool}
          {==}

def H.shr_top(+n: Nat, +w: Word(1n+n)) -> {H.is_ones(1n+n, Word.shr(1n+n, w)) == False{} : Bool}:
  match w:
    case WCon{b, +t}:
      H.pad_top(n, t)

# Nat
# ---

# 20 × x
def H.t20(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+p:
      20n+H.t20(p)

def H.t20_mono(+x: Nat, +y: Nat, h: PN.Le(x, y)) -> PN.Le(H.t20(x), H.t20(y)):
  match x:
    case 0n:
      PN.le_zero(H.t20(y))
    case 1n+p:
      match y:
        case 0n:
          Empty.absurd(PN.Le(H.t20(1n+p), 0n), h)
        case 1n+q:
          H.t20_mono(p, q, h)

# 20x < 20y gives x < y
def H.t20_lt(+x: Nat, +y: Nat, h: PN.Le(1n+H.t20(x), H.t20(y))) -> PN.Le(1n+x, y):
  match x y:
    case _ 0n:
      Empty.absurd(PN.Le(1n+x, 0n), h)
    case 0n 1n+q:
      PN.le_zero(q)
    case 1n+p 1n+q:
      H.t20_lt(p, q, h)

def H.le_t20(+x: Nat) -> PN.Le(x, H.t20(x)):
  match x:
    case 0n:
      Unit{}
    case 1n+p:
      PN.le_trans(p, H.t20(p), 19n+H.t20(p), H.le_t20(p), PN.le_add_l(19n, H.t20(p)))

# 20 × 2x = 2 × 20x
def H.t20_double(+x: Nat) -> {H.t20(Nat.double(x)) == Nat.double(H.t20(x)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      %H.t20_double(p) : {40n+H.t20(Nat.double(p)) == 40n+_ : Nat}
      {==}

# a + (k + b) = k + (a + b)
def H.add_k(+a: Nat, +k: Nat, +b: Nat) -> {Nat.add(a, Nat.add(k, b)) == Nat.add(k, Nat.add(a, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      %H.add_k(a, q, b) : {Nat.add(a, 1n+Nat.add(q, b)) == 1n+_ : Nat}
      PN.add_succ_r(a, Nat.add(q, b))

# 16x + 4x = 20x
def H.t20_shifts(+x: Nat) -> {Nat.add(PN.D(4n, x), PN.D(2n, x)) == H.t20(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.add(PN.D(4n, p), Nat.add(4n, PN.D(2n, p))), Nat.add(4n, Nat.add(PN.D(4n, p), PN.D(2n, p))),
        H.add_k(PN.D(4n, p), 4n, PN.D(2n, p))) : {16n+_ == 20n+H.t20(p) : Nat}
      %Equal.sym(Nat, Nat.add(PN.D(4n, p), PN.D(2n, p)), H.t20(p), H.t20_shifts(p)) : {20n+_ == 20n+H.t20(p) : Nat}
      {==}

# n + m <= F gives m <= F - n
def H.le_sub_add(+n: Nat, +m: Nat, +F: Nat, h: PN.Le(Nat.add(n, m), F)) -> PN.Le(m, Nat.sub(F, n)):
  match n:
    case 0n:
      match F:
        case 0n:
          h
        case 1n+q:
          h
    case 1n+p:
      match F:
        case 0n:
          Empty.absurd(PN.Le(m, 0n), h)
        case 1n+q:
          H.le_sub_add(p, m, q, h)

# n + m <= F gives n <= F
def H.le_add_part(+n: Nat, +m: Nat, +F: Nat, h: PN.Le(Nat.add(n, m), F)) -> PN.Le(n, F):
  PN.le_trans(n, Nat.add(n, m), F, PN.le_add_r(n, m), h)

def H.le_double(+x: Nat) -> PN.Le(x, Nat.double(x)):
  match x:
    case 0n:
      Unit{}
    case 1n+p:
      PN.le_succ(p, Nat.double(p), H.le_double(p))

# j shifts left
def H.shlj(j: Nat, +n: Nat, w: Word(n)) -> Word(n):
  match j:
    case 0n:
      w
    case 1n+q:
      Word.shl(n, H.shlj(q, n, w))

# j shifts left below 2^n are exact
def H.shlj_ex(+j: Nat, +n: Nat, +w: Word(n), +h: PN.Le(1n+PN.D(j, Word.to_nat(n, w)), H.W(n))) ->
  {Word.to_nat(n, H.shlj(j, n, w)) == PN.D(j, Word.to_nat(n, w)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+q:
      +X = Word.to_nat(n, w)
      +Y = PN.D(q, X)
      +sq = H.shlj(q, n, w)
      +ih = H.shlj_ex(q, n, w, PN.le_trans(1n+Y, 1n+Nat.double(Y), H.W(n), H.le_double(Y), h))
      Equal.trans(Nat, Word.to_nat(n, Word.shl(n, sq)), Nat.double(Word.to_nat(n, sq)), Nat.double(Y),
        H.shl_ex(n, sq, PN.le_rw_l(1n+Nat.double(Y), 1n+Nat.double(Word.to_nat(n, sq)), H.W(n),
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Y, Word.to_nat(n, sq), Equal.sym(Nat, Word.to_nat(n, sq), Y, ih)), h)),
        Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(n, sq), Y, ih))

# 20x below 2^n, for x <= P where 2^4 + 20P = 2^n
def H.t20_bound(+n: Nat, +X: Nat, +P: Nat, +hP: {Nat.add(H.W(4n), H.t20(P)) == H.W(n) : Nat}, +hx: PN.Le(X, P)) ->
  PN.Le(1n+H.t20(X), H.W(n)):
  PN.le_trans(1n+H.t20(X), 1n+H.t20(P), H.W(n), H.t20_mono(X, P, hx),
    PN.le_rw_r(1n+H.t20(P), Nat.add(H.W(4n), H.t20(P)), H.W(n), hP, PN.le_add_l(15n, H.t20(P))))

# 16x + 4x, the module's 20 × x, is exact for x <= P
def H.tex_w(+n: Nat, +w: Word(n), +P: Nat, +hP: {Nat.add(H.W(4n), H.t20(P)) == H.W(n) : Nat},
  +hx: PN.Le(Word.to_nat(n, w), P)) ->
  {Word.to_nat(n, Word.add(n, H.shlj(4n, n, w), H.shlj(2n, n, w))) == H.t20(Word.to_nat(n, w)) : Nat}:
  +X = Word.to_nat(n, w)
  +b0 = H.t20_bound(n, X, P, hP, hx)
  +D4 = PN.D(4n, X)
  +D2 = PN.D(2n, X)
  +ts = H.t20_shifts(X)
  +s4 = H.shlj(4n, n, w)
  +s2 = H.shlj(2n, n, w)
  +bsum = PN.le_rw_l(1n+H.t20(X), 1n+Nat.add(D4, D2), H.W(n), Equal.cong(Nat, Nat, z => 1n+z, H.t20(X), Nat.add(D4, D2), Equal.sym(Nat, Nat.add(D4, D2), H.t20(X), ts)), b0)
  +e4 = H.shlj_ex(4n, n, w, PN.le_trans(1n+D4, 1n+Nat.add(D4, D2), H.W(n), PN.le_add_r(D4, D2), bsum))
  +e2 = H.shlj_ex(2n, n, w, PN.le_trans(1n+D2, 1n+Nat.add(D4, D2), H.W(n), PN.le_add_l(D4, D2), bsum))
  +esum = Equal.trans(Nat, Nat.add(Word.to_nat(n, s4), Word.to_nat(n, s2)), Nat.add(D4, Word.to_nat(n, s2)), Nat.add(D4, D2),
    Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(n, s2)), Word.to_nat(n, s4), D4, e4),
    Equal.cong(Nat, Nat, z => Nat.add(D4, z), Word.to_nat(n, s2), D2, e2))
  +ha = PN.le_rw_l(1n+Nat.add(D4, D2), 1n+Nat.add(Word.to_nat(n, s4), Word.to_nat(n, s2)), H.W(n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(D4, D2), Nat.add(Word.to_nat(n, s4), Word.to_nat(n, s2)),
      Equal.sym(Nat, Nat.add(Word.to_nat(n, s4), Word.to_nat(n, s2)), Nat.add(D4, D2), esum)), bsum)
  Equal.trans(Nat, Word.to_nat(n, Word.add(n, s4, s2)), Nat.add(D4, D2), H.t20(X),
    Equal.trans(Nat, Word.to_nat(n, Word.add(n, s4, s2)), Nat.add(Word.to_nat(n, s4), Word.to_nat(n, s2)), Nat.add(D4, D2),
      H.add_ex(n, s4, s2, ha), esum),
    ts)

# Comparisons
# -----------

def H.rel_nge(c: Cmp, +x: Nat, +y: Nat, h: PN.Rel(c, x, y), e: {Cmp.is_ge(c) == False{} : Bool}) -> PN.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(PN.Le(1n+x, y), PN.true_ne_false(e))
    case GT{}:
      Empty.absurd(PN.Le(1n+x, y), PN.true_ne_false(e))

def H.rel_ngt(c: Cmp, +x: Nat, +y: Nat, h: PN.Rel(c, x, y), e: {Cmp.is_gt(c) == False{} : Bool}) -> PN.Le(x, y):
  match c:
    case LT{}:
      PN.weaken(x, y, h)
    case EQ{}:
      %h : PN.Le(x, _)
      PN.le_refl(x)
    case GT{}:
      Empty.absurd(PN.Le(x, y), PN.true_ne_false(e))

def H.rel_le(c: Cmp, +x: Nat, +y: Nat, h: PN.Rel(c, x, y), e: {Cmp.is_le(c) == True{} : Bool}) -> PN.Le(x, y):
  match c:
    case LT{}:
      PN.weaken(x, y, h)
    case EQ{}:
      %h : PN.Le(x, _)
      PN.le_refl(x)
    case GT{}:
      Empty.absurd(PN.Le(x, y), PN.false_ne_true(e))

def H.rel_lt(c: Cmp, +x: Nat, +y: Nat, h: PN.Rel(c, x, y), l: PN.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({Cmp.is_lt(EQ{}) == True{} : Bool}, PN.not_succ_le(y, PN.le_rw_l(1n+x, 1n+y, y, Equal.cong(Nat, Nat, z => 1n+z, x, y, h), l)))
    case GT{}:
      Empty.absurd({Cmp.is_lt(GT{}) == True{} : Bool}, PN.not_succ_le(y, PN.le_trans(1n+y, x, y, h, PN.weaken(x, y, l))))

# Running to a status of 1
# ------------------------

# a call that gives the results [1]
def H.GoodO(c: Wa.Wasm.Call) -> Type:
  match c:
    case Wa.Wasm.Call.done{rs, _, _}:
      {rs == [1] : List<&2, U32>}
    case Wa.Wasm.Call.trap{_}:
      Empty
    case Wa.Wasm.Call.not_done{}:
      Empty

def H.GoodO.plus(c: Wa.Wasm.Call, g: H.GoodO(c)) -> H.GoodO(Wa.Wasm.call.plus(c)):
  match c:
    case Wa.Wasm.Call.done{rs, m, n}:
      g
    case Wa.Wasm.Call.trap{m}:
      g
    case Wa.Wasm.Call.not_done{}:
      g

def H.GO(F: Nat, st: Wa.Wasm.Step) -> Type:
  match st:
    case Wa.Wasm.Step.next{fr, m}:
      H.GoodO(Wa.Wasm.call.go(F, H.TS(), H.FS(1, False{}), [fr], m))
    case Wa.Wasm.Step.call{_, _, _}:
      Empty
    case Wa.Wasm.Step.done{rs, _}:
      {rs == [1] : List<&2, U32>}
    case Wa.Wasm.Step.trap{_}:
      Empty

def H.GO.stepped(F: Nat, st: Wa.Wasm.Step, h: H.GO(F, st)) ->
  H.GoodO(Wa.Wasm.call.stepped(st, [], frs => m => Wa.Wasm.call.go(F, H.TS(), H.FS(1, False{}), frs, m))):
  match st:
    case Wa.Wasm.Step.next{fr, m}:
      H.GoodO.plus(Wa.Wasm.call.go(F, H.TS(), H.FS(1, False{}), [fr], m), h)
    case Wa.Wasm.Step.call{callee, caller, m}:
      Empty.absurd(H.GoodO(Wa.Wasm.call.plus(Wa.Wasm.call.go(F, H.TS(), H.FS(1, False{}), [callee, caller], m))), h)
    case Wa.Wasm.Step.done{rs, m}:
      h
    case Wa.Wasm.Step.trap{m}:
      h

# a run gives [1] when it does after n steps, with the fuel left
def H.extO(n: Nat, +st: Wa.Wasm.Step, +F: Nat, hF: PN.Le(n, F), g: H.GO(Nat.sub(F, n), H.steps(n, H.FS(1, False{}), st))) -> H.GO(F, st):
  match n:
    case 0n:
      match F:
        case 0n:
          g
        case 1n+q:
          g
    case 1n+p:
      match st:
        case Wa.Wasm.Step.next{fr, m}:
          match F:
            case 0n:
              Empty.absurd(H.GO(0n, Wa.Wasm.Step.next{fr, m}), hF)
            case 1n+F1:
              H.GO.stepped(F1, Wa.Wasm.step(H.TS(), H.FS(1, False{}), fr, m), H.extO(p, Wa.Wasm.step(H.TS(), H.FS(1, False{}), fr, m), F1, hF, g))
        case Wa.Wasm.Step.call{callee, caller, m}:
          Empty.absurd(Empty, g)
        case Wa.Wasm.Step.done{rs, m}:
          g
        case Wa.Wasm.Step.trap{m}:
          g

# x < P gives x + 2 <= 2^n
def H.small(+n: Nat, +X: Nat, +P: Nat, +hP: {Nat.add(H.W(4n), H.t20(P)) == H.W(n) : Nat}, h: PN.Le(1n+X, P)) ->
  PN.Le(2n+X, H.W(n)):
  PN.le_trans(2n+X, 1n+H.t20(P), H.W(n), PN.le_trans(1n+X, P, H.t20(P), h, H.le_t20(P)),
    PN.le_rw_r(1n+H.t20(P), Nat.add(H.W(4n), H.t20(P)), H.W(n), hP, PN.le_add_l(15n, H.t20(P))))

# Identities of words
# -------------------

# an addition does not depend on the order of its terms
def H.add_comm(+n: Nat, +a: Word(n), +b: Word(n), +c: Bool) ->
  {Word.adc(n, a, b, False{}, c) == Word.adc(n, b, a, False{}, c) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b c:
        case WCon{False{}, +at} WCon{False{}, +bt} False{}:
          %H.add_comm(p, at, bt, False{}) : {WCon{False{}, Word.adc(p, at, bt, False{}, False{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          %H.add_comm(p, at, bt, False{}) : {WCon{True{}, Word.adc(p, at, bt, False{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          %H.add_comm(p, at, bt, False{}) : {WCon{True{}, Word.adc(p, at, bt, False{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          %H.add_comm(p, at, bt, True{}) : {WCon{False{}, Word.adc(p, at, bt, False{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          %H.add_comm(p, at, bt, False{}) : {WCon{True{}, Word.adc(p, at, bt, False{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, +at} WCon{False{}, +bt} True{}:
          %H.add_comm(p, at, bt, True{}) : {WCon{False{}, Word.adc(p, at, bt, False{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          %H.add_comm(p, at, bt, True{}) : {WCon{False{}, Word.adc(p, at, bt, False{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          %H.add_comm(p, at, bt, True{}) : {WCon{True{}, Word.adc(p, at, bt, False{}, True{})} == WCon{True{}, _} : Word(1n+p)}
          {==}

# adding all ones and a carry leaves a word as it was
def H.s1(+n: Nat, +t: Word(n)) -> {Word.adc(n, t, Word.zero(n), True{}, True{}) == t : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{False{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), True{}, True{}), r, H.s1(p, r)) : {WCon{False{}, _} == WCon{False{}, r} : Word(1n+p)}
          {==}
        case WCon{True{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), True{}, True{}), r, H.s1(p, r)) : {WCon{True{}, _} == WCon{True{}, r} : Word(1n+p)}
          {==}

# adding 1, then all ones, leaves a word as it was
def H.incdec(+n: Nat, +t: Word(n)) ->
  {Word.adc(n, Word.adc(n, t, Word.zero(n), False{}, True{}), Word.zero(n), True{}, False{}) == t : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{False{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), False{}, False{}), r, H.z0(p, r)) :
            {Word.adc(1n+p, WCon{True{}, _}, Word.zero(1n+p), True{}, False{}) == WCon{False{}, r} : Word(1n+p)}
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), True{}, True{}), r, H.s1(p, r)) : {WCon{False{}, _} == WCon{False{}, r} : Word(1n+p)}
          {==}
        case WCon{True{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, Word.adc(p, r, Word.zero(p), False{}, True{}), Word.zero(p), True{}, False{}), r, H.incdec(p, r)) :
            {WCon{True{}, _} == WCon{True{}, r} : Word(1n+p)}
          {==}

# x + 1 - 1 = x
def H.sub_add1(+n: Nat, +x: Word(n)) -> {Word.sub(n, Word.add(n, x, H.one(n)), H.one(n)) == x : Word(n)}:
  match n:
    case 0n:
      match x:
        case WNil{}:
          {==}
    case 1n+p:
      match x:
        case WCon{False{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), False{}, False{}), r, H.z0(p, r)) :
            {Word.sub(1n+p, WCon{True{}, _}, H.one(1n+p)) == WCon{False{}, r} : Word(1n+p)}
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), True{}, True{}), r, H.s1(p, r)) : {WCon{False{}, _} == WCon{False{}, r} : Word(1n+p)}
          {==}
        case WCon{True{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, Word.adc(p, r, Word.zero(p), False{}, True{}), Word.zero(p), True{}, False{}), r, H.incdec(p, r)) :
            {WCon{True{}, _} == WCon{True{}, r} : Word(1n+p)}
          {==}

# The host, for the status 1
# --------------------------

def H.M1() -> Wa.Wasm.Module:
  H.mod(1, False{})

# run gave [1]: out of memory
def H.ranO(c: Wa.Wasm.Call, g: H.GoodO(c)) ->
  {Wa.Wasm.run.ran(Wa.Wasm.invoked(c, H.M1())) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  match c:
    case Wa.Wasm.Call.done{vs, mem, n}:
      %Equal.sym(List<&2, U32>, vs, [1], g) :
        {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{_, mem, n}, H.M1())) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
      {==}
    case Wa.Wasm.Call.trap{mem}:
      Empty.absurd({Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.trap{mem}, H.M1())) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}, g)
    case Wa.Wasm.Call.not_done{}:
      Empty.absurd({Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.not_done{}, H.M1())) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}, g)

# run(16, k) after store 12, when 0 < p and 7 <= F
def H.runO.s2(+F: Nat, +a: U32, +k: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes,
  hp: {U32.is_lt(0, p) == True{} : Bool}, hF: PN.Le(7n, F)) ->
  H.GO(F, Wa.Wasm.step.stored(U32.is_lt(0, p), True{}, 12, H.nx(a, k), H.rest2(1), [], 1n, [],
    [a, k, 2, H.nx(a, k), 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes})):
  %Equal.sym(Bool, U32.is_lt(0, p), True{}, hp) :
    H.GO(F, Wa.Wasm.step.stored(_, True{}, 12, H.nx(a, k), H.rest2(1), [], 1n, [],
      [a, k, 2, H.nx(a, k), 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes}))
  H.extO(7n, Wa.Wasm.Step.next{Wa.Wasm.Frame{H.rest2(1), [], 1n, [], [a, k, 2, H.nx(a, k), 0, 0, 0, 0]},
    Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write32(bytes, 12, H.nx(a, k))}}, F, hF, {==})

# run(16, k) after store 8, when 0 < p and 18 <= F
def H.runO.s1(+F: Nat, +a: U32, +k: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes,
  +hp: {U32.is_lt(0, p) == True{} : Bool}, +hF: PN.Le(18n, F)) ->
  H.GO(F, Wa.Wasm.step.stored(U32.is_lt(0, p), True{}, 8, 0, H.rest1(1), [], 1n, [],
    [a, k, 2, 0, 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes})):
  %Equal.sym(Bool, U32.is_lt(0, p), True{}, hp) :
    H.GO(F, Wa.Wasm.step.stored(_, True{}, 8, 0, H.rest1(1), [], 1n, [],
      [a, k, 2, 0, 0, 0, 0, 0], Wa.Wasm.Memory{p, lim, gs, bytes}))
  +b1 = Wa.Wasm.write32(bytes, 8, 0)
  H.extO(11n, Wa.Wasm.Step.next{Wa.Wasm.Frame{H.rest1(1), [], 1n, [], [a, k, 2, 0, 0, 0, 0, 0]}, Wa.Wasm.Memory{p, lim, gs, b1}},
    F, H.le_add_part(11n, 7n, F, hF),
    H.runO.s2(Nat.sub(F, 11n), a, k, p, lim, gs, b1, hp, H.le_sub_add(11n, 7n, F, hF)))

# run(a, k) gives [1], when 0 < p and 23 <= F
def H.runO(+F: Nat, +a: U32, +k: U32, +p: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes,
  hp: {U32.is_lt(0, p) == True{} : Bool}, +hF: PN.Le(23n, F)) ->
  H.GoodO(Wa.Wasm.call(F, H.TS(), H.FS(1, False{}), 1n, Wa.Wasm.Func{1, 6n, H.body(1, False{})}, [a, k], Wa.Wasm.Memory{p, lim, gs, bytes})):
  H.extO(5n, Wa.Wasm.Step.next{Wa.Wasm.Frame{H.body(1, False{}), [], 1n, [], [a, k, 0, 0, 0, 0, 0, 0]}, Wa.Wasm.Memory{p, lim, gs, bytes}},
    F, H.le_add_part(5n, 18n, F, hF),
    H.runO.s1(Nat.sub(F, 5n), a, k, p, lim, gs, bytes, hp, H.le_sub_add(5n, 18n, F, hF)))

# The input fits
# --------------

def H.or_r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# the input's k bytes from 16 fit in p pages, when 16 + k does not wrap and
# its last byte's page is below p
def H.fits(+k: U32, +p: U32, c1: {U32.is_lt(U32.add(16, k), 16) == False{} : Bool},
  hX: {U32.is_lt(U32.shrn(U32.sub(U32.add(16, k), 1), 16n), p) == True{} : Bool}) -> {Wa.Wasm.fits(p, 16, k) == True{} : Bool}:
  +E = U32.add(16, k)
  %Equal.sym(Bool, U32.is_lt(E, 16), False{}, c1) :
    {Wa.Wasm.fits.end(_, p, E) == True{} : Bool}
  H.or_r(U32.is_zero(E), U32.is_lt(U32.shrn(U32.sub(E, 1), 16n), p), hX)

# x + 1 <= 1 gives x < 1, for x = z >> 1
def H.hX1(+Z: U32, c3: {U32.is_le(U32.add(U32.shr(Z), 1), 1) == True{} : Bool}) -> {U32.is_lt(U32.shr(Z), 1) == True{} : Bool}:
  match Z:
    case U32{+zw}:
      +X = U32.shr(U32{zw})
      +A = U32.add(X, 1)
      +inc = {H.inc(32n, Word.shr(32n, zw), H.shr_top(31n, zw)) : {U32.to_nat(A) == 1n+U32.to_nat(X) : Nat}}
      +le = H.rel_le(U32.cmp(A, 1), U32.to_nat(A), U32.to_nat(1), PN.U32.rel(A, 1), c3)
      H.rel_lt(U32.cmp(X, 1), U32.to_nat(X), U32.to_nat(1), PN.U32.rel(X, 1), PN.le_rw_l(U32.to_nat(A), 1n+U32.to_nat(X), U32.to_nat(1), inc, le))

# x < 1 + (x + 1 - 1), for x = z >> 1
def H.hX2(+Z: U32) -> {U32.is_lt(U32.shr(Z), U32.add(1, U32.sub(U32.add(U32.shr(Z), 1), 1))) == True{} : Bool}:
  match Z:
    case U32{+zw}:
      +Xw = Word.shr(32n, zw)
      +X = {U32{Xw} : U32}
      +A = U32.add(X, 1)
      %Equal.sym(Word(32n), Word.sub(32n, Word.add(32n, Xw, H.one(32n)), H.one(32n)), Xw, H.sub_add1(32n, Xw)) :
        {U32.is_lt(X, U32{Word.add(32n, H.one(32n), _)}) == True{} : Bool}
      %Equal.sym(Word(32n), Word.adc(32n, H.one(32n), Xw, False{}, False{}), Word.adc(32n, Xw, H.one(32n), False{}, False{}),
        H.add_comm(32n, H.one(32n), Xw, False{})) : {U32.is_lt(X, U32{_}) == True{} : Bool}
      +inc = {H.inc(32n, Xw, H.shr_top(31n, zw)) : {U32.to_nat(A) == 1n+U32.to_nat(X) : Nat}}
      H.rel_lt(U32.cmp(X, A), U32.to_nat(X), U32.to_nat(A), PN.U32.rel(X, A),
        PN.le_rw_r(1n+U32.to_nat(X), 1n+U32.to_nat(X), U32.to_nat(A), Equal.sym(Nat, U32.to_nat(A), 1n+U32.to_nat(X), inc), PN.le_refl(1n+U32.to_nat(X))))

# 0 < 1 + (x + 1 - 1), for x = z >> 1
def H.pos_np(+Z: U32) -> {U32.is_lt(0, U32.add(1, U32.sub(U32.add(U32.shr(Z), 1), 1))) == True{} : Bool}:
  match Z:
    case U32{+zw}:
      +Xw = Word.shr(32n, zw)
      +X = {U32{Xw} : U32}
      +A = U32.add(X, 1)
      %Equal.sym(Word(32n), Word.sub(32n, Word.add(32n, Xw, H.one(32n)), H.one(32n)), Xw, H.sub_add1(32n, Xw)) :
        {U32.is_lt(0, U32{Word.add(32n, H.one(32n), _)}) == True{} : Bool}
      %Equal.sym(Word(32n), Word.adc(32n, H.one(32n), Xw, False{}, False{}), Word.adc(32n, Xw, H.one(32n), False{}, False{}),
        H.add_comm(32n, H.one(32n), Xw, False{})) : {U32.is_lt(0, U32{_}) == True{} : Bool}
      +inc = {H.inc(32n, Xw, H.shr_top(31n, zw)) : {U32.to_nat(A) == 1n+U32.to_nat(X) : Nat}}
      H.rel_lt(U32.cmp(0, A), U32.to_nat(0), U32.to_nat(A), PN.U32.rel(0, A),
        PN.le_rw_r(1n, 1n+U32.to_nat(X), U32.to_nat(A), Equal.sym(Nat, U32.to_nat(A), 1n+U32.to_nat(X), inc), PN.le_zero(U32.to_nat(X))))

# The bounds
# ----------

# the word of n bits whose z lowest bits are clear, and the others set
def H.fwc(n: Nat, z: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match z:
        case 0n:
          WCon{True{}, H.fwc(p, 0n)}
        case 1n+q:
          WCon{False{}, H.fwc(p, q)}

# 2^z + that word = 2^n
def H.fwc_val(+n: Nat, +z: Nat, h: PN.Le(z, n)) -> {Nat.add(H.W(z), Word.to_nat(n, H.fwc(n, z))) == H.W(n) : Nat}:
  match n:
    case 0n:
      match z:
        case 0n:
          {==}
        case 1n+q:
          Empty.absurd({Nat.add(H.W(1n+q), Word.to_nat(0n, H.fwc(0n, 1n+q))) == H.W(0n) : Nat}, h)
    case 1n+p:
      match z:
        case 0n:
          %H.fwc_val(p, 0n, PN.le_zero(p)) : {2n+Nat.double(Word.to_nat(p, H.fwc(p, 0n))) == Nat.double(_) : Nat}
          {==}
        case 1n+q:
          %H.fwc_val(p, q, h) : {Nat.add(Nat.double(H.W(q)), Nat.double(Word.to_nat(p, H.fwc(p, q)))) == Nat.double(_) : Nat}
          H.dd(H.W(q), Word.to_nat(p, H.fwc(p, q)))

def H.pred(z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n+q:
      q

# a + x = a + y gives x = y
def H.lcancel(+a: Nat, -x: Nat, -y: Nat, e: {Nat.add(a, x) == Nat.add(a, y) : Nat}) -> {x == y : Nat}:
  match a:
    case 0n:
      e
    case 1n+p:
      H.lcancel(p, x, y, Equal.cong(Nat, Nat, z => H.pred(z), 1n+Nat.add(p, x), 1n+Nat.add(p, y), e))

def H.cancel(-E: Nat, -Fu: Nat, -Fv: Nat, +A: Nat, -Pt: Nat, -W: Nat, e1: {Fu == Fv : Nat},
  e2: {Nat.add(A, Fv) == W : Nat}, e3: {Nat.add(A, Pt) == W : Nat}, h: PN.Le(E, Fu)) -> PN.Le(E, Pt):
  PN.le_rw_r(E, Fu, Pt, Equal.trans(Nat, Fu, Fv, Pt, e1,
    H.lcancel(A, Fv, Pt, Equal.trans(Nat, Nat.add(A, Fv), W, Nat.add(A, Pt), e2, Equal.sym(Nat, Nat.add(A, Pt), W, e3)))), h)

def H.lit_fw() -> {4294967280 == U32{H.fwc(32n, 4n)} : U32}:
  {==}

# a + n <= 2^32 - 16 = 20P
def H.hE(+kw: Word(32n), -P: Nat, hP: {Nat.add(H.W(4n), H.t20(P)) == H.W(32n) : Nat},
  c2: {U32.is_gt(U32.add(20, U32{kw}), 4294967280) == False{} : Bool}) -> PN.Le(U32.to_nat(U32.add(20, U32{kw})), H.t20(P)):
  +E = U32.add(20, U32{kw})
  +fw = H.fwc(32n, 4n)
  +c2w = Equal.trans(Bool, U32.is_gt(E, U32{fw}), U32.is_gt(E, 4294967280), False{},
    Equal.cong(U32, Bool, z => U32.is_gt(E, z), U32{fw}, 4294967280, Equal.sym(U32, 4294967280, U32{fw}, H.lit_fw())), c2)
  +ngt = H.rel_ngt(U32.cmp(E, U32{fw}), U32.to_nat(E), U32.to_nat(U32{fw}), PN.U32.rel(E, U32{fw}), c2w)
  H.cancel(U32.to_nat(E), U32.to_nat(U32{fw}), Word.to_nat(32n, fw), H.W(4n), H.t20(P), H.W(32n), PN.u32_to_nat(fw),
    H.fwc_val(32n, 4n, Unit{}), hP, ngt)

# 20 × t20(2^4 x) = 2^4 × 20x
def H.t20_D4(+x: Nat) -> {H.t20(PN.D(4n, x)) == PN.D(4n, H.t20(x)) : Nat}:
  +x1 = Nat.double(x)
  +x2 = Nat.double(x1)
  +x3 = Nat.double(x2)
  Equal.trans(Nat, H.t20(Nat.double(x3)), Nat.double(H.t20(x3)), Nat.double(Nat.double(Nat.double(Nat.double(H.t20(x))))),
    H.t20_double(x3),
    Equal.cong(Nat, Nat, z => Nat.double(z), H.t20(x3), Nat.double(Nat.double(Nat.double(H.t20(x)))),
      Equal.trans(Nat, H.t20(x3), Nat.double(H.t20(x2)), Nat.double(Nat.double(Nat.double(H.t20(x)))),
        H.t20_double(x2),
        Equal.cong(Nat, Nat, z => Nat.double(z), H.t20(x2), Nat.double(Nat.double(H.t20(x))),
          Equal.trans(Nat, H.t20(x2), Nat.double(H.t20(x1)), Nat.double(Nat.double(H.t20(x))),
            H.t20_double(x1),
            Equal.cong(Nat, Nat, z => Nat.double(z), H.t20(x1), Nat.double(H.t20(x)), H.t20_double(x)))))))

# 0x0CCC...C, nibble by nibble: 12 + 16 × the rest
def H.pat(j: Nat) -> Nat:
  match j:
    case 0n:
      0n
    case 1n+q:
      Nat.add(12n, PN.D(4n, H.pat(q)))

def H.e4(j: Nat) -> Nat:
  match j:
    case 0n:
      4n
    case 1n+q:
      4n+H.e4(q)

# 2^4 + 20 × pat(j) = 2^(4 + 4j)
def H.pat_val(+j: Nat) -> {Nat.add(H.W(4n), H.t20(H.pat(j))) == H.W(H.e4(j)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+q:
      %H.pat_val(q) : {256n+H.t20(PN.D(4n, H.pat(q))) == PN.D(4n, _) : Nat}
      %Equal.sym(Nat, H.t20(PN.D(4n, H.pat(q))), PN.D(4n, H.t20(H.pat(q))), H.t20_D4(H.pat(q))) :
        {256n+_ == 256n+PN.D(4n, H.t20(H.pat(q))) : Nat}
      {==}

# 2^4 + 20 × 214748364 = 2^32
def H.hP() -> {Nat.add(H.W(4n), H.t20(H.pat(7n))) == H.W(32n) : Nat}:
  %{{==} : {H.e4(7n) == 32n : Nat}} : {Nat.add(H.W(4n), H.t20(H.pat(7n))) == H.W(_) : Nat}
  H.pat_val(7n)

def H.h1g(j: Nat, h: PN.Le(1n, j)) -> PN.Le(U32.to_nat(1), H.pat(j)):
  match j:
    case 0n:
      Empty.absurd(PN.Le(U32.to_nat(1), H.pat(0n)), h)
    case 1n+q:
      Unit{}

def H.h1() -> PN.Le(U32.to_nat(1), H.pat(7n)):
  H.h1g(7n, Unit{})

# The function alloc
# ------------------

def H.plusN(n: Nat, c: Wa.Wasm.Call) -> Wa.Wasm.Call:
  match n:
    case 0n:
      c
    case 1n+p:
      Wa.Wasm.call.plus(H.plusN(p, c))

def H.A.B2() -> List<&2, Wa.Wasm.Instr>:
  [Wa.Wasm.Instr.local_get{3}, Wa.Wasm.Instr.memory_size{}, Wa.Wasm.Instr.op{Wa.Wasm.Op.le_u{}}, Wa.Wasm.Instr.br_if{0},
   Wa.Wasm.Instr.local_get{3}, Wa.Wasm.Instr.memory_size{}, Wa.Wasm.Instr.op{Wa.Wasm.Op.sub{}}, Wa.Wasm.Instr.memory_grow{},
   Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}]

def H.A.B1() -> List<&2, Wa.Wasm.Instr>:
  [Wa.Wasm.Instr.local_get{1}, Wa.Wasm.Instr.const{16}, Wa.Wasm.Instr.op{Wa.Wasm.Op.lt_u{}}, Wa.Wasm.Instr.br_if{0},
   Wa.Wasm.Instr.local_get{1}, Wa.Wasm.Instr.const{4294967280}, Wa.Wasm.Instr.op{Wa.Wasm.Op.gt_u{}}, Wa.Wasm.Instr.br_if{0},
   Wa.Wasm.Instr.local_get{1}, Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.op{Wa.Wasm.Op.sub{}}, Wa.Wasm.Instr.const{16},
   Wa.Wasm.Instr.op{Wa.Wasm.Op.shr_u{}}, Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.op{Wa.Wasm.Op.add{}}, Wa.Wasm.Instr.local_set{3},
   Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, H.A.B2()}, Wa.Wasm.Instr.const{16}, Wa.Wasm.Instr.local_set{2}]

def H.A.LA1() -> List<&2, Wa.Wasm.Label>:
  [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}]

def H.A.LA2() -> List<&2, Wa.Wasm.Label>:
  Con{Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.const{16}, Wa.Wasm.Instr.local_set{2}], 0n}, H.A.LA1()}

def H.A.E(+k: U32) -> U32:
  U32.add(16, k)

def H.A.X(+k: U32) -> U32:
  U32.shrn(U32.sub(H.A.E(k), 1), 16n)

def H.A.need(+k: U32) -> U32:
  U32.add(H.A.X(k), 1)

def H.A.L0(+k: U32) -> List<&2, U32>:
  [k, H.A.E(k), 4294967295, 0]

def H.A.L3(+k: U32) -> List<&2, U32>:
  [k, H.A.E(k), 4294967295, H.A.need(k)]

def H.A.BP1(+k: U32, c: Bool) -> Wa.Wasm.Frame:
  Wa.Wasm.Frame{List.drop(&2, Wa.Wasm.Instr, H.A.B1(), 3n), H.A.LA1(), 1n, [Bool.to_u32(c)], H.A.L0(k)}

def H.A.BP2(+k: U32, c: Bool) -> Wa.Wasm.Frame:
  Wa.Wasm.Frame{List.drop(&2, Wa.Wasm.Instr, H.A.B1(), 7n), H.A.LA1(), 1n, [Bool.to_u32(c)], H.A.L0(k)}

def H.A.BP3(+k: U32, c: Bool) -> Wa.Wasm.Frame:
  Wa.Wasm.Frame{List.drop(&2, Wa.Wasm.Instr, H.A.B2(), 3n), H.A.LA2(), 1n, [Bool.to_u32(c)], H.A.L3(k)}

def H.A.mem(+m: U32, gs: List<&2, Bool>) -> Wa.Wasm.Memory:
  Wa.Wasm.Memory{1, Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}

# the pages after a memory.grow that succeeds
def H.A.np(+k: U32) -> U32:
  U32.add(1, U32.sub(H.A.need(k), 1))

def H.A.c4(+k: U32, +m: U32) -> Bool:
  U32.is_ge(H.A.np(k), 1) && U32.is_le(H.A.np(k), Wa.Wasm.min(m, 65536))

def H.A.GP(+k: U32, +m: U32, gs: List<&2, Bool>, c: Bool) -> Wa.Wasm.Step:
  Wa.Wasm.step.within(c, 1, H.A.np(k), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{},
    [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}], H.A.LA2(), 1n, [], H.A.L3(k))

# the step of a grow within the limit: c is the engine's answer, and gs its
# answers from that one on
def H.A.GG(+k: U32, +m: U32, gs: List<&2, Bool>, c: Bool) -> Wa.Wasm.Step:
  Wa.Wasm.step.grown(c, 1, H.A.np(k), Wa.Wasm.min(m, 65536), List.drop(&2, Bool, gs, 1n), Wa.Wasm.Bytes.zero{},
    [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.eq{}}, Wa.Wasm.Instr.br_if{1}], H.A.LA2(), 1n, [], H.A.L3(k))

# what the host does with alloc's call c
def H.AO(+f: Nat, +k: U32, +i: List<&2, Word(8n)>, c: Wa.Wasm.Call) -> Type:
  {Wa.Wasm.run.alloced(Wa.Wasm.invoked(c, H.M1()), f, k, i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}

# the input's pages after a memory.grow within the limit, which the engine
# grants (G), or refuses: alloc then gives -1
def H.A.al5(G: Bool, +kw: Word(32n), +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, e5: {Wa.Wasm.grants(gs) == G : Bool},
  +e1: {U32.is_lt(H.A.E(U32{kw}), 16) == False{} : Bool}) ->
  H.AO(87n, U32{kw}, i, H.plusN(31n, Wa.Wasm.call.stepped(H.A.GG(U32{kw}, m, gs, Wa.Wasm.grants(gs)), [],
    frs => mm => Wa.Wasm.call.go(55n, H.TS(), H.FS(1, False{}), frs, mm)))):
  match G:
    case True{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, Wa.Wasm.grants(gs), True{}, e5) :
        H.AO(87n, k, i, H.plusN(31n, Wa.Wasm.call.stepped(H.A.GG(k, m, gs, _), [], frs => mm => Wa.Wasm.call.go(55n, H.TS(), H.FS(1, False{}), frs, mm))))
      +bw = Wa.Wasm.write.bytes(i, 16, Wa.Wasm.Bytes.zero{})
      +memw = {Wa.Wasm.Memory{H.A.np(k), Wa.Wasm.min(m, 65536), List.drop(&2, Bool, gs, 1n), bw} : Wa.Wasm.Memory}
      %Equal.sym(Bool, Wa.Wasm.fits(H.A.np(k), 16, k), True{},
        H.fits(k, H.A.np(k), e1, H.hX2(U32.shrn(U32.sub(H.A.E(k), 1), 15n)))) :
        {Wa.Wasm.run.written(_, 46n, Wa.Wasm.Instance{H.M1(), memw}, 16, k) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
      H.ranO(Wa.Wasm.call(46n, H.TS(), H.FS(1, False{}), 1n, Wa.Wasm.Func{1, 6n, H.body(1, False{})}, [16, k], memw),
        H.runO(46n, 16, k, H.A.np(k), Wa.Wasm.min(m, 65536), List.drop(&2, Bool, gs, 1n), bw,
          H.pos_np(U32.shrn(U32.sub(H.A.E(k), 1), 15n)), Unit{}))
    case False{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, Wa.Wasm.grants(gs), False{}, e5) :
        H.AO(87n, k, i, H.plusN(31n, Wa.Wasm.call.stepped(H.A.GG(k, m, gs, _), [], frs => mm => Wa.Wasm.call.go(55n, H.TS(), H.FS(1, False{}), frs, mm))))
      {==}

# the input's pages after a memory.grow: within the limit (B), or past it
def H.A.al4(B: Bool, +kw: Word(32n), +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, e4: {H.A.c4(U32{kw}, m) == B : Bool},
  +e1: {U32.is_lt(H.A.E(U32{kw}), 16) == False{} : Bool}) ->
  H.AO(87n, U32{kw}, i, H.plusN(31n, Wa.Wasm.call.stepped(H.A.GP(U32{kw}, m, gs, H.A.c4(U32{kw}, m)), [],
    frs => mm => Wa.Wasm.call.go(55n, H.TS(), H.FS(1, False{}), frs, mm)))):
  match B:
    case True{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, H.A.c4(k, m), True{}, e4) :
        H.AO(87n, k, i, H.plusN(31n, Wa.Wasm.call.stepped(H.A.GP(k, m, gs, _), [], frs => mm => Wa.Wasm.call.go(55n, H.TS(), H.FS(1, False{}), frs, mm))))
      H.A.al5(Wa.Wasm.grants(gs), kw, i, m, gs, {==}, e1)
    case False{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, H.A.c4(k, m), False{}, e4) :
        H.AO(87n, k, i, H.plusN(31n, Wa.Wasm.call.stepped(H.A.GP(k, m, gs, _), [], frs => mm => Wa.Wasm.call.go(55n, H.TS(), H.FS(1, False{}), frs, mm))))
      {==}

# the memory holds the input already, or must grow
def H.A.al3(B: Bool, +kw: Word(32n), +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +e3: {U32.is_le(H.A.need(U32{kw}), 1) == B : Bool},
  +e1: {U32.is_lt(H.A.E(U32{kw}), 16) == False{} : Bool}) ->
  H.AO(87n, U32{kw}, i,
    H.plusN(27n, Wa.Wasm.call.go(60n, H.TS(), H.FS(1, False{}), [H.A.BP3(U32{kw}, U32.is_le(H.A.need(U32{kw}), 1))], H.A.mem(m, gs)))):
  match B:
    case True{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, U32.is_le(H.A.need(k), 1), True{}, e3) :
        H.AO(87n, k, i, H.plusN(27n, Wa.Wasm.call.go(60n, H.TS(), H.FS(1, False{}), [H.A.BP3(k, _)], H.A.mem(m, gs))))
      +bw = Wa.Wasm.write.bytes(i, 16, Wa.Wasm.Bytes.zero{})
      +memw = {Wa.Wasm.Memory{1, Wa.Wasm.min(m, 65536), gs, bw} : Wa.Wasm.Memory}
      %Equal.sym(Bool, Wa.Wasm.fits(1, 16, k), True{},
        H.fits(k, 1, e1, H.hX1(U32.shrn(U32.sub(H.A.E(k), 1), 15n), e3))) :
        {Wa.Wasm.run.written(_, 54n, Wa.Wasm.Instance{H.M1(), memw}, 16, k) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
      H.ranO(Wa.Wasm.call(54n, H.TS(), H.FS(1, False{}), 1n, Wa.Wasm.Func{1, 6n, H.body(1, False{})}, [16, k], memw),
        H.runO(54n, 16, k, 1, Wa.Wasm.min(m, 65536), gs, bw, {==}, Unit{}))
    case False{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, U32.is_le(H.A.need(k), 1), False{}, e3) :
        H.AO(87n, k, i, H.plusN(27n, Wa.Wasm.call.go(60n, H.TS(), H.FS(1, False{}), [H.A.BP3(k, _)], H.A.mem(m, gs))))
      H.A.al4(H.A.c4(k, m), kw, i, m, gs, {==}, e1)

# the input ends at 2^32 - 16 or below
def H.A.al2(B: Bool, +kw: Word(32n), +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +e2: {U32.is_gt(H.A.E(U32{kw}), 4294967280) == B : Bool},
  +e1: {U32.is_lt(H.A.E(U32{kw}), 16) == False{} : Bool}) ->
  H.AO(87n, U32{kw}, i,
    H.plusN(14n, Wa.Wasm.call.go(73n, H.TS(), H.FS(1, False{}), [H.A.BP2(U32{kw}, U32.is_gt(H.A.E(U32{kw}), 4294967280))], H.A.mem(m, gs)))):
  match B:
    case True{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, U32.is_gt(H.A.E(k), 4294967280), True{}, e2) :
        H.AO(87n, k, i, H.plusN(14n, Wa.Wasm.call.go(73n, H.TS(), H.FS(1, False{}), [H.A.BP2(k, _)], H.A.mem(m, gs))))
      {==}
    case False{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, U32.is_gt(H.A.E(k), 4294967280), False{}, e2) :
        H.AO(87n, k, i, H.plusN(14n, Wa.Wasm.call.go(73n, H.TS(), H.FS(1, False{}), [H.A.BP2(k, _)], H.A.mem(m, gs))))
      H.A.al3(U32.is_le(H.A.need(k), 1), kw, i, m, gs, {==}, e1)

# 16 + n does not wrap
def H.A.al1(B: Bool, +kw: Word(32n), +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +e1: {U32.is_lt(H.A.E(U32{kw}), 16) == B : Bool}) ->
  H.AO(87n, U32{kw}, i,
    H.plusN(10n, Wa.Wasm.call.go(77n, H.TS(), H.FS(1, False{}), [H.A.BP1(U32{kw}, U32.is_lt(H.A.E(U32{kw}), 16))], H.A.mem(m, gs)))):
  match B:
    case True{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, U32.is_lt(H.A.E(k), 16), True{}, e1) :
        H.AO(87n, k, i, H.plusN(10n, Wa.Wasm.call.go(77n, H.TS(), H.FS(1, False{}), [H.A.BP1(k, _)], H.A.mem(m, gs))))
      {==}
    case False{}:
      +k = {U32{kw} : U32}
      %Equal.sym(Bool, U32.is_lt(H.A.E(k), 16), False{}, e1) :
        H.AO(87n, k, i, H.plusN(10n, Wa.Wasm.call.go(77n, H.TS(), H.FS(1, False{}), [H.A.BP1(k, _)], H.A.mem(m, gs))))
      H.A.al2(U32.is_gt(H.A.E(k), 4294967280), kw, i, m, gs, {==}, e1)

# alloc, then run: out of memory, for an input of k bytes
def H.A.top(+kw: Word(32n), +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>) ->
  H.AO(87n, U32{kw}, i, Wa.Wasm.call(87n, H.TS(), H.FS(1, False{}), 1n, Cr.Cir.alloc(0), [U32{kw}], H.A.mem(m, gs))):
  H.A.al1(U32.is_lt(H.A.E(U32{kw}), 16), kw, i, m, gs, {==})

# the fuel does not depend on the engine's answers gs
def H.oom.len(n: Maybe<&2, U32>, +i: List<&2, Word(8n)>, +m: U32) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run.sized(n, f, Wa.Wasm.Instance{H.M1(), H.A.mem(m, gs)}, i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  match n:
    case None{}:
      (0n, gs => {==})
    case Some{+k}:
      match k:
        case U32{+kw}:
          (87n, gs => H.A.top(kw, i, m, gs))

def H.oom.mem(b: Bool, +i: List<&2, Word(8n)>, +m: U32) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(b, Wa.Wasm.Memory{1, Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{16, []}}, H.M1()), i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  match b:
    case False{}:
      (0n, gs => {==})
    case True{}:
      H.oom.len(Wa.Wasm.length32(i), i, m)

# the module that halts with 1 is valid (kernel-playbook Rule 1: a closed
# computation in a def of its own)
def H.valid1() -> {Wa.Wasm.valid.module(H.mod(1, False{})) == True{} : Bool}:
  {==}

# an instantiation of a decoded module: its validation, then the rest
def H.inst.dec(+x: Wa.Wasm.Module, +m: U32, +gs: List<&2, Bool>) ->
  {Wa.Wasm.instantiate.decoded(Some{x}, m, gs) == Wa.Wasm.instantiate.valid(Wa.Wasm.valid.module(x), x, m, gs) : Wa.Wasm.Made}:
  {==}

# a run, as the host makes it: the instantiation of the decoded module
def H.run.eq(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>) ->
  {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.run.made(f, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i) : Wa.Wasm.Outcome}:
  {==}

# what H.oom.mem gives, as a run of the module that halts with 1
def H.oom.fin(+f0: Nat, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  pr: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(U32.is_le(1, m), Wa.Wasm.Memory{1, Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}), Some{Wa.Wasm.Segment{16, []}}, H.M1()), i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  {Wa.Wasm.run(f0, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  +X = H.mod(1, False{})
  +rest = {(
    %Equal.sym(Maybe<&2, Wa.Wasm.Module>, Wa.Wasm.decode.module(C.Compiler.halt(1)), Some{X}, H.decoded(1, {==})) :
      {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(_, m, gs), i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
    %Equal.sym(Wa.Wasm.Made, Wa.Wasm.instantiate.decoded(Some{X}, m, gs), Wa.Wasm.instantiate.valid(Wa.Wasm.valid.module(X), X, m, gs), H.inst.dec(X, m, gs)) :
      {Wa.Wasm.run.made(f0, _, i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
    %Equal.sym(Bool, Wa.Wasm.valid.module(X), True{}, H.valid1()) :
      {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(_, X, m, gs), i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
    pr) : {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(C.Compiler.halt(1)), m, gs), i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}}
  Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run(f0, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}),
    Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(C.Compiler.halt(1)), m, gs), i), Wa.Wasm.Outcome.out_of_memory{},
    H.run.eq(f0, C.Compiler.halt(1), i, m, gs), rest)

# what H.oom.mem gives, at its one fuel for all of the engine's answers
def H.oom.all(+i: List<&2, Word(8n)>, +m: U32,
  q: &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(U32.is_le(1, m), Wa.Wasm.Memory{1, Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}), Some{Wa.Wasm.Segment{16, []}}, H.M1()), i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  (+f0, pr) = q
  (f0, gs => H.oom.fin(f0, i, m, gs, pr(gs)))

# a module that halts at once with the status 1 runs out of memory, in one
# fuel for each engine with the same pages
def halt.oom.proof(+i: List<&2, Word(8n)>, +m: U32) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  H.oom.all(i, m, H.oom.mem(U32.is_le(1, m), i, m))
