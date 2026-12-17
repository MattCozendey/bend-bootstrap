# compiler: the simulation of Cir's statements
# ============================================
#
# Every Cir statement's compiled code simulates Cir.exec.go (and Cir.exec.with)
# under multi-frame WASM execution (S.msteps), handling both top-level run
# (in_func = False, base = 8, callers = Nil{}) and helper functions
# (in_func = True, base = 0, callers = Con{cf, rest}), including alloc/make/
# release builtins, switches (br_table/arm/switch_end), while loops, helper
# calls, emit, and halt.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../need_big.bend as N
import ./instrs_round_trip.bend as I
import ./module_round_trip.bend as M
import ./module_valid.bend as V
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_relation.bend as Q
import ./simulation_write_frame.bend as F
import ./simulation_expr.bend as E
import ./simulation_alloc_emit.bend as A

# Frame layout, outer labels, and OOM targets
# -------------------------------------------

def EXM(-B: Wa.Wasm.Memory -> Data) -> Data:
  Sigma<&2, &2, Wa.Wasm.Memory, m => B(m)>

def EXB(-B: Wa.Wasm.Bytes -> Data) -> Data:
  Sigma<&2, &2, Wa.Wasm.Bytes, m => B(m)>

def EXL(-B: List<&2, U32> -> Data) -> Data:
  Sigma<&2, &2, List<&2, U32>, l => B(l)>

def EXU(-B: U32 -> Data) -> Data:
  Sigma<&2, &2, U32, x => B(x)>

# run's outer block label
def RL() -> Wa.Wasm.Label:
  Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}

# outer block label of run (in_func = False) or a helper of res results (in_func = True)
def OuterLbl(in_func: Bool, +res: Nat) -> Wa.Wasm.Label:
  match in_func:
    case False{}:
      RL()
    case True{}:
      Wa.Wasm.Label{res, None{}, [], 0n}

# the locals of a frame holding registers rg (and run's header locals when in_func = False)
def StmtLoc(in_func: Bool, +base: U32, +a: U32, +n: U32, +on: U32, +R: Nat, +rg: List<&2, U32>, +loc: List<&2, U32>) -> Data:
  match in_func:
    case False{}:
      S.P2({base == 8 : U32}, S.P2({List.length(&2, U32, rg) == R : Nat},
        EXU(nx0 => EXU(t => EXU(nd => EXU(ad => {loc == Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg) : List<&2, U32>}))))))
    case True{}:
      S.P2({base == 0 : U32}, S.P2({List.length(&2, U32, rg) == R : Nat}, {loc == rg : List<&2, U32>}))

# StmtLoc gives E.ExprLoc
def sloc.eloc(in_func: Bool, +base: U32, +a: U32, +n: U32, +on: U32, +R: Nat, +rg: List<&2, U32>, +loc: List<&2, U32>,
  +h: StmtLoc(in_func, base, a, n, on, R, rg, loc)) -> E.ExprLoc(in_func, base, a, n, rg, loc):
  match in_func:
    case False{}:
      (+eb, (_, (+nx0, (+t, (+nd, (+ad, +el)))))) = h
      (eb, (
        (%Equal.sym(List<&2, U32>, loc, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), el) : {List.get(&2, U32, _, 0n) == Some{a} : Maybe<&2, U32>}; {==}),
        ((%Equal.sym(List<&2, U32>, loc, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), el) : {List.get(&2, U32, _, 1n) == Some{n} : Maybe<&2, U32>}; {==}),
         (%Equal.sym(List<&2, U32>, loc, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), el) : {List.drop(&2, U32, _, 8n) == rg : List<&2, U32>}; A.drop0(rg)))))
    case True{}:
      (+eb, (_, +el)) = h
      (eb, el)

def sloc.len(in_func: Bool, +base: U32, +a: U32, +n: U32, +on: U32, +R: Nat, +rg: List<&2, U32>, +loc: List<&2, U32>,
  h: StmtLoc(in_func, base, a, n, on, R, rg, loc)) -> {List.length(&2, U32, rg) == R : Nat}:
  match in_func:
    case False{}:
      (_, (hl, _)) = h
      hl
    case True{}:
      (_, (hl, _)) = h
      hl

def sloc.base(in_func: Bool, +base: U32, +a: U32, +n: U32, +on: U32, +R: Nat, +rg: List<&2, U32>, +loc: List<&2, U32>,
  h: StmtLoc(in_func, base, a, n, on, R, rg, loc)) -> {base == Bool.pick(U32, in_func, 0, 8) : U32}:
  match in_func:
    case False{}:
      (eb, _) = h
      eb
    case True{}:
      (eb, _) = h
      eb

# OOM configuration reached upon out-of-memory inside run or a helper function
def OomStep(in_func: Bool, +oom: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mm: Wa.Wasm.Memory) -> S.MStep:
  match in_func:
    case False{}:
      S.MStep.done{[1], mm}
    case True{}:
      S.mstep.of(Wa.Wasm.Step.done{oom, mm}, callers)

def b.to.n(b: Bool) -> Nat:
  match b:
    case False{}: 1n
    case True{}: 0n

def ft(e: {False{} == True{} : Bool}) -> Empty:
  N.le_rw_l(0n, 1n, 0n, Equal.sym(Nat, 1n, 0n, Equal.cong(Bool, Nat, b => b.to.n(b), False{}, True{}, e)), Unit{})

# Frame context invariants for OOM and callers
def FrameOK(in_func: Bool, +can_oom: Bool, +oom: List<&2, U32>, +res: Nat, +callers: List<&2, Wa.Wasm.Frame>) -> Data:
  match in_func:
    case False{}:
      S.P2({can_oom == True{} : Bool}, S.P2({oom == Nil{} : List<&2, U32>}, S.P2({res == 1n : Nat}, {callers == Nil{} : List<&2, Wa.Wasm.Frame>})))
    case True{}:
      S.P2({can_oom == Bool.not(List.is_empty(&2, U32, oom)) : Bool},
        S.P2({V.ok.oom(oom, res) == True{} : Bool},
          Sigma<&2, &2, Wa.Wasm.Frame, cf => Sigma<&2, &2, List<&2, Wa.Wasm.Frame>, rest => {callers == Con{cf, rest} : List<&2, Wa.Wasm.Frame>}>>))

# Depths
# ------

def dep(s: Cr.Cir.Stmt) -> Nat:
  match s:
    case Cr.Cir.Stmt.nop{}:
      0n
    case Cr.Cir.Stmt.set{_, _}:
      0n
    case Cr.Cir.Stmt.store{_, _, _}:
      0n
    case Cr.Cir.Stmt.alloc{_}:
      2n
    case Cr.Cir.Stmt.make{_, _, _, _, _}:
      2n
    case Cr.Cir.Stmt.release{_}:
      0n
    case Cr.Cir.Stmt.emit{_}:
      4n
    case Cr.Cir.Stmt.seq{a, b}:
      Nat.add(dep(a), dep(b))
    case Cr.Cir.Stmt.if{_, t, e}:
      2n+Nat.add(dep(t), dep(e))
    case Cr.Cir.Stmt.br_table{_, n}:
      1n+n
    case Cr.Cir.Stmt.arm{inner, body, rem}:
      1n+Nat.add(rem, Nat.add(dep(inner), dep(body)))
    case Cr.Cir.Stmt.switch_end{inner, other}:
      1n+Nat.add(dep(inner), dep(other))
    case Cr.Cir.Stmt.while{_, body}:
      2n+dep(body)
    case Cr.Cir.Stmt.call{_, _, _, _}:
      2n
    case Cr.Cir.Stmt.halt{_}:
      2n

# Helper function compilation invariant
def FuncEntry(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>, +MX: U32, +MD: U32,
  +idx: Nat, f: Cr.Cir.Func) -> Data:
  match f:
    case Cr.Cir.Func{p, regs, body, ret, oom}:
      +q = List.length(&2, Cr.Cir.Expr, ret)
      S.P2({V.ok.func(funcs, Cr.Cir.Func{p, regs, body, ret, oom}) == True{} : Bool},
      S.P2(N.Le(8n+regs, U32.to_nat(MX)),
      S.P2(N.Le(dep(body), U32.to_nat(MD)),
        EXU(ti => EXU(bti =>
          S.P2({Wa.Wasm.func.at(fns, U32.add(5, U32.from_nat(idx))) == Some{Cr.Cir.func.compile(Cr.Cir.Func{p, regs, body, ret, oom}, ti, bti)} : Maybe<&2, Wa.Wasm.Func>},
          S.P2({Wa.Wasm.type.at(ts, ti) == Some{Wa.Wasm.Type{p, q}} : Maybe<&2, Wa.Wasm.Type>},
               {Wa.Wasm.blocktype(ts, Cr.Cir.func.blocktype(q, bti)) == Some{Wa.Wasm.Type{0n, q}} : Maybe<&2, Wa.Wasm.Type>})))))))

def FuncsOK.go(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +all_fs: List<&2, Cr.Cir.Func>,
  +MX: U32, +MD: U32, fs: List<&2, Cr.Cir.Func>, +idx: Nat) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{f, rest}:
      S.P2(FuncEntry(ts, fns, all_fs, MX, MD, idx, f), FuncsOK.go(ts, fns, all_fs, MX, MD, rest, 1n+idx))

def FuncsOK(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>, +MX: U32, +MD: U32) -> Data:
  FuncsOK.go(ts, fns, funcs, MX, MD, funcs, 0n)

def add.zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, add.zero(p))

def add.sr(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == Nat.add(1n+a, b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), Nat.add(1n+p, b), add.sr(p, b))

def is.somef(x: Maybe<&2, Cr.Cir.Func>) -> Data:
  match x:
    case None{}: Empty
    case Some{_}: Unit

def none.somef(-y: Cr.Cir.Func, e: {None{} == Some{y} : Maybe<&2, Cr.Cir.Func>}) -> Empty:
  %Equal.sym(Maybe<&2, Cr.Cir.Func>, None{}, Some{y}, e) : is.somef(_)
  Unit{}

def un.somef(+d: Cr.Cir.Func, x: Maybe<&2, Cr.Cir.Func>) -> Cr.Cir.Func:
  match x:
    case None{}: d
    case Some{v}: v

def somef.inj(+a: Cr.Cir.Func, +b: Cr.Cir.Func, e: {Some{a} == Some{b} : Maybe<&2, Cr.Cir.Func>}) -> {a == b : Cr.Cir.Func}:
  Equal.cong(Maybe<&2, Cr.Cir.Func>, Cr.Cir.Func, m => un.somef(a, m), Some{a}, Some{b}, e)

def funcs.ok.get.go(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +all_fs: List<&2, Cr.Cir.Func>,
  +MX: U32, +MD: U32, fs: List<&2, Cr.Cir.Func>, +base: Nat, +k: Nat, +f: Cr.Cir.Func,
  h: FuncsOK.go(ts, fns, all_fs, MX, MD, fs, base),
  e: {List.get(&2, Cr.Cir.Func, fs, k) == Some{f} : Maybe<&2, Cr.Cir.Func>}) ->
  FuncEntry(ts, fns, all_fs, MX, MD, Nat.add(base, k), f):
  match fs k:
    case Nil{} _:
      Empty.absurd(FuncEntry(ts, fns, all_fs, MX, MD, Nat.add(base, k), f), none.somef(f, e))
    case Con{+hd, _} 0n:
      (h1, _) = h
      %Equal.sym(Nat, Nat.add(base, 0n), base, add.zero(base)) : FuncEntry(ts, fns, all_fs, MX, MD, _, f)
      %somef.inj(hd, f, e) : FuncEntry(ts, fns, all_fs, MX, MD, base, _)
      h1
    case Con{_, +tl} 1n+kp:
      (_, hr) = h
      %Equal.sym(Nat, Nat.add(base, 1n+kp), Nat.add(1n+base, kp), add.sr(base, kp)) : FuncEntry(ts, fns, all_fs, MX, MD, _, f)
      funcs.ok.get.go(ts, fns, all_fs, MX, MD, tl, 1n+base, kp, f, hr, e)

def funcs.ok.get(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +MX: U32, +MD: U32, +fn: U32, +f: Cr.Cir.Func,
  h: FuncsOK(ts, fns, funcs, MX, MD),
  e: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{f} : Maybe<&2, Cr.Cir.Func>}) ->
  FuncEntry(ts, fns, funcs, MX, MD, U32.to_nat(fn), f):
  funcs.ok.get.go(ts, fns, funcs, MX, MD, funcs, 0n, U32.to_nat(fn), f, h, e)

# Halt outcome agreement
# ----------------------

def HaltOK(+s0: U32, +nx: U32, +pg: U32, +on: U32, +ou: List<&2, Word(8n)>, +mm: Wa.Wasm.Memory) -> Data:
  {Wa.Wasm.run.status(U32.is_zero(s0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), mm) ==
    Cr.Cir.ended.halt(U32.is_zero(s0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), Wa.Wasm.fits(pg, Cr.Cir.at(nx), on), ou) : Wa.Wasm.Outcome}

# Postconditions
# --------------

def SPost.halt(+s0: U32, st2: Cr.Cir.State, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes) -> Data:
  match st2:
    case Cr.Cir.State{_, _, _, nx2, _, _, pg2, _, _, ou2, on2}:
      S.EX(N2 => EXM(mm => S.P2(
        {S.msteps(N2, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) == S.MStep.done{[s0], mm} : S.MStep},
        HaltOK(s0, nx2, pg2, on2, ou2, mm))))

# exact simulation of o, ending with answers gs2
def SPost.to(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat) -> Data:
  match o:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2}:
          S.EX(N2 => EXL(loc2 => EXB(m2 => S.P2(
            {S.msteps(N2, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
              Q.Cfg(K, ls1, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2}) : S.MStep},
            S.P2(StmtLoc(in_func, base, a, n, on2, R, rg2, loc2),
                 Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2))))))
    case Cr.Cir.Out.br{k, st2}:
      match st2:
        case Cr.Cir.State{rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2}:
          S.EX(N2 => EXL(loc2 => EXB(m2 => S.P2(
            {S.msteps(N2, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
              S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, ls, k), res, [], loc2, Wa.Wasm.Memory{pg2, lm2, gs2, m2}), callers) : S.MStep},
            S.P2(StmtLoc(in_func, base, a, n, on2, R, rg2, loc2),
                 Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2))))))
    case Cr.Cir.Out.halt{s0, st2}:
      SPost.halt(s0, st2, ts, fns, X, ls, res, loc, callers, pg, lm, gs, m)
    case Cr.Cir.Out.out_of_memory{}:
      S.EX(N2 => EXM(mm =>
        {S.msteps(N2, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) == OomStep(in_func, oom, callers, mm) : S.MStep}))
    case Cr.Cir.Out.trap{}:
      Unit
    case Cr.Cir.Out.not_done{}:
      S.is.next(S.msteps(fu, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})))

def SPost(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat) -> Data:
  SPost.to(o, fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs, m, P, G)

# engine refusal ends with OomStep (only possible when can_oom == True)
def OOM(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +oom: List<&2, U32>, +res: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes) -> Data:
  S.P2({can_oom == True{} : Bool},
    S.EX(N2 => EXM(mm => S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
      {S.msteps(N2, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) == OomStep(in_func, oom, callers, mm) : S.MStep})))))

# generalized post: either exact simulation with k dropped grants, or an engine refusal
def GPost(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat) -> Data:
  S.OR(
    S.EX(k => SPost.to(o, fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, S.Drop(k, gs), m, P, G)),
    OOM(ts, fns, in_func, can_oom, oom, res, X, ls, loc, callers, pg, lm, gs, m))

# Composing posts
# ---------------

def post.pre.to(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs1: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +Xi: List<&2, Wa.Wasm.Instr>, +loci: List<&2, U32>, +pgi: U32, +lmi: U32, +mi: Wa.Wasm.Bytes, +N0: Nat,
  +e0: {S.msteps(N0, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Xi, ls, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi}) : S.MStep},
  +fui: Nat, hf: N.Le(fu, Nat.add(N0, fui)),
  p: SPost.to(o, fui, ts, fns, in_func, base, oom, res, R, Xi, ls, K, ls1, a, n, loci, callers, pgi, lmi, gs1, gs2, mi, P, G)) ->
  SPost.to(o, fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs2, m, P, G):
  match o:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl, hI))))) = p
          +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, ls, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (loc2, (m2, (S.steps.then(N0, N2, ts, fns, C0, C1,
            Q.Cfg(K, ls1, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2}), e0, eq), (hl, hI)))))
    case Cr.Cir.Out.br{+k, st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl, hI))))) = p
          +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, ls, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (loc2, (m2, (S.steps.then(N0, N2, ts, fns, C0, C1,
            S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, ls, k), res, [], loc2, Wa.Wasm.Memory{pg2, lm2, gs2, m2}), callers), e0, eq), (hl, hI)))))
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          (+N2, (+mm, (eq, ok))) = p
          +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, ls, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (mm, (S.steps.then(N0, N2, ts, fns, C0, C1, S.MStep.done{[s0], mm}, e0, eq), ok)))
    case Cr.Cir.Out.out_of_memory{}:
      (+N2, (+mm, eq)) = p
      +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Xi, ls, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
      (Nat.add(N0, N2), (mm, S.steps.then(N0, N2, ts, fns, C0, C1, OomStep(in_func, oom, callers, mm), e0, eq)))
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Xi, ls, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
      S.next.wrap(fu, fui, N0, ts, fns, C0, C1, hf, e0, p)

# prefix and suffix steps under Cir.exec.no_br (used by if and while)
def post.nobr.wrap.to(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs1: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +Xi: List<&2, Wa.Wasm.Instr>, +lsi: List<&2, Wa.Wasm.Label>, +Ki: List<&2, Wa.Wasm.Instr>, +lsi1: List<&2, Wa.Wasm.Label>,
  +loci: List<&2, U32>, +pgi: U32, +lmi: U32, +mi: Wa.Wasm.Bytes, +N0: Nat,
  +e0: {S.msteps(N0, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Xi, lsi, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi}) : S.MStep},
  +fui: Nat, hf: N.Le(fu, Nat.add(N0, fui)),
  +N1: Nat, suf: @loc2: List<&2, U32> -> @pg2: U32 -> @lm2: U32 -> @m2: Wa.Wasm.Bytes ->
    {S.msteps(N1, ts, fns, Q.Cfg(Ki, lsi1, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2})) ==
      Q.Cfg(K, ls1, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2}) : S.MStep},
  p: SPost.to(o, fui, ts, fns, in_func, base, oom, res, R, Xi, lsi, Ki, lsi1, a, n, loci, callers, pgi, lmi, gs1, gs2, mi, P, G)) ->
  SPost.to(Cr.Cir.exec.no_br(o), fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs2, m, P, G):
  match o:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl, hI))))) = p
          +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, lsi, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          +C2 = Q.Cfg(Ki, lsi1, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2})
          +C3 = Q.Cfg(K, ls1, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2})
          (Nat.add(N0, Nat.add(N2, N1)), (loc2, (m2, (S.steps.then(N0, Nat.add(N2, N1), ts, fns, C0, C1, C3, e0,
            S.steps.then(N2, N1, ts, fns, C1, C2, C3, eq, suf(loc2, pg2, lm2, m2))), (hl, hI)))))
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          (+N2, (+mm, (eq, ok))) = p
          +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, lsi, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (mm, (S.steps.then(N0, N2, ts, fns, C0, C1, S.MStep.done{[s0], mm}, e0, eq), ok)))
    case Cr.Cir.Out.out_of_memory{}:
      (+N2, (+mm, eq)) = p
      +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Xi, lsi, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
      (Nat.add(N0, N2), (mm, S.steps.then(N0, N2, ts, fns, C0, C1, OomStep(in_func, oom, callers, mm), e0, eq)))
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      +C0 = Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Xi, lsi, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
      S.next.wrap(fu, fui, N0, ts, fns, C0, C1, hf, e0, p)

def gpost.nobr.wrap(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +Xi: List<&2, Wa.Wasm.Instr>, +lsi: List<&2, Wa.Wasm.Label>, +Ki: List<&2, Wa.Wasm.Instr>, +lsi1: List<&2, Wa.Wasm.Label>,
  +loci: List<&2, U32>, +pgi: U32, +lmi: U32, +mi: Wa.Wasm.Bytes, +N0: Nat,
  +e0: {S.msteps(N0, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Xi, lsi, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs, mi}) : S.MStep},
  +fui: Nat, hf: N.Le(fu, Nat.add(N0, fui)),
  +N1: Nat, suf: @loc2: List<&2, U32> -> @pg2: U32 -> @lm2: U32 -> @gs2: List<&2, Bool> -> @m2: Wa.Wasm.Bytes ->
    {S.msteps(N1, ts, fns, Q.Cfg(Ki, lsi1, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2})) ==
      Q.Cfg(K, ls1, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2}) : S.MStep},
  p: GPost(o, fui, ts, fns, in_func, can_oom, base, oom, res, R, Xi, lsi, Ki, lsi1, a, n, loci, callers, pgi, lmi, gs, mi, P, G)) ->
  GPost(Cr.Cir.exec.no_br(o), fu, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, m, P, G):
  match p:
    case Inl{(+k, r)}:
      Inl{(k, post.nobr.wrap.to(o, fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs, S.Drop(k, gs), m, P, G,
        Xi, lsi, Ki, lsi1, loci, pgi, lmi, mi, N0, e0, fui, hf, N1, loc2 => pg2 => lm2 => m2 => suf(loc2, pg2, lm2, S.Drop(k, gs), m2), r))}
    case Inr{(hco, (+N2, (+mm, (+k, (hg, eq)))))}:
      Inr{(hco, (Nat.add(N0, N2), (mm, (k, (hg, S.steps.then(N0, N2, ts, fns,
        Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
        Q.Cfg(Xi, lsi, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs, mi}),
        OomStep(in_func, oom, callers, mm), e0, eq))))))}

def gpost.pre(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +Xi: List<&2, Wa.Wasm.Instr>, +loci: List<&2, U32>, +pgi: U32, +lmi: U32, +mi: Wa.Wasm.Bytes, +N0: Nat,
  +e0: {S.msteps(N0, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Xi, ls, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs, mi}) : S.MStep},
  +fui: Nat, hf: N.Le(fu, Nat.add(N0, fui)),
  p: GPost(o, fui, ts, fns, in_func, can_oom, base, oom, res, R, Xi, ls, K, ls1, a, n, loci, callers, pgi, lmi, gs, mi, P, G)) ->
  GPost(o, fu, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, m, P, G):
  match p:
    case Inl{(+k, r)}:
      Inl{(k, post.pre.to(o, fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs, S.Drop(k, gs), m, P, G,
        Xi, loci, pgi, lmi, mi, N0, e0, fui, hf, r))}
    case Inr{(hco, (+N2, (+mm, (+k, (hg, eq)))))}:
      Inr{(hco, (Nat.add(N0, N2), (mm, (k, (hg, S.steps.then(N0, N2, ts, fns,
        Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
        Q.Cfg(Xi, ls, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs, mi}),
        OomStep(in_func, oom, callers, mm), e0, eq))))))}

def gpost.then.next(more: Cr.Cir.State -> Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K1: List<&2, Wa.Wasm.Instr>,
  +K: List<&2, Wa.Wasm.Instr>, +ls2: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +rg2: List<&2, U32>, +cl2: Cr.Cir.Cells, +fr2: U32, +nx2: U32, +fi2: U32, +im2: U32, +pg2: U32, +lm2: U32,
  +inp2: List<&2, Word(8n)>, +ou2: List<&2, Word(8n)>, +on2: U32, +loc2: List<&2, U32>, +m2: Wa.Wasm.Bytes, +k1: Nat, +N2: Nat,
  +eq: {S.msteps(N2, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(K1, ls, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}) : S.MStep},
  rnext: GPost(more(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), fu, ts, fns, in_func, can_oom, base, oom, res, R,
    K1, ls, K, ls2, a, n, loc2, callers, pg2, lm2, S.Drop(k1, gs), m2, P, G)) ->
  GPost(more(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), fu, ts, fns, in_func, can_oom, base, oom, res, R,
    X, ls, K, ls2, a, n, loc, callers, pg, lm, gs, m, P, G):
  match rnext:
    case Inl{(+k2, r2)}:
      Inl{(Nat.add(k1, k2), (%Equal.sym(List<&2, Bool>, S.Drop(Nat.add(k1, k2), gs), S.Drop(k2, S.Drop(k1, gs)), S.drop.add(k1, gs, k2)) :
        SPost.to(more(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls2, a, n, loc, callers, pg, lm, gs, _, m, P, G);
        post.pre.to(more(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls2, a, n, loc, callers, pg, lm, gs, S.Drop(k1, gs), S.Drop(k2, S.Drop(k1, gs)), m, P, G,
          K1, loc2, pg2, lm2, m2, N2, eq, fu, N.le_add_l(N2, fu), r2)))}
    case Inr{(hco, (+N3, (+mm, (+k2, (hg, eq2)))))}:
      Inr{(hco, (Nat.add(N2, N3), (mm, (Nat.add(k1, k2), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k1, k2)),
        List.get(&2, Bool, S.Drop(k1, gs), k2), Some{False{}}, S.get.add(k1, gs, k2), hg),
        S.steps.then(N2, N3, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
          Q.Cfg(K1, ls, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}), OomStep(in_func, oom, callers, mm), eq, eq2))))))}

def gpost.then(o1: Cr.Cir.Out, more: Cr.Cir.State -> Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K1: List<&2, Wa.Wasm.Instr>,
  +K: List<&2, Wa.Wasm.Instr>, +ls2: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  p: GPost(o1, fu, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K1, ls, a, n, loc, callers, pg, lm, gs, m, P, G),
  kont: @rg2: List<&2, U32> -> @cl2: Cr.Cir.Cells -> @fr2: U32 -> @nx2: U32 -> @fi2: U32 -> @im2: U32 -> @pg2: U32 -> @lm2: U32 ->
    @inp2: List<&2, Word(8n)> -> @ou2: List<&2, Word(8n)> -> @on2: U32 -> @loc2: List<&2, U32> -> @m2: Wa.Wasm.Bytes -> @gs1: List<&2, Bool> ->
    StmtLoc(in_func, base, a, n, on2, R, rg2, loc2) ->
    Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2) ->
    GPost(more(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), fu, ts, fns, in_func, can_oom, base, oom, res, R,
      K1, ls, K, ls2, a, n, loc2, callers, pg2, lm2, gs1, m2, P, G)) ->
  GPost(Cr.Cir.exec.then(o1, more), fu, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K, ls2, a, n, loc, callers, pg, lm, gs, m, P, G):
  match o1:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match p:
            case Inl{(+k1, (+N2, (+loc2, (+m2, (+eq, (hl, hI))))))}:
              gpost.then.next(more, fu, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K1, K, ls2, a, n, loc, callers, pg, lm, gs, m, P, G,
                rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, loc2, m2, k1, N2, eq,
                kont(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, loc2, m2, S.Drop(k1, gs), hl, hI))
            case Inr{q}:
              Inr{q}
    case Cr.Cir.Out.br{_, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          match p:
            case Inl{(k1, r1)}: Inl{(k1, r1)}
            case Inr{q}: Inr{q}
    case Cr.Cir.Out.halt{_, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          match p:
            case Inl{(k1, r1)}: Inl{(k1, r1)}
            case Inr{q}: Inr{q}
    case Cr.Cir.Out.out_of_memory{}:
      match p:
        case Inl{(k1, r1)}: Inl{(k1, r1)}
        case Inr{q}: Inr{q}
    case Cr.Cir.Out.trap{}:
      match p:
        case Inl{(k1, r1)}: Inl{(k1, r1)}
        case Inr{q}: Inr{q}
    case Cr.Cir.Out.not_done{}:
      match p:
        case Inl{(k1, r1)}: Inl{(k1, r1)}
        case Inr{q}: Inr{q}

def spost.le(o: Cr.Cir.Out, +fu1: Nat, +fu2: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat, h: N.Le(fu2, fu1),
  p: SPost.to(o, fu1, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs2, m, P, G)) ->
  SPost.to(o, fu2, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs2, m, P, G):
  match o:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: p
    case Cr.Cir.Out.br{_, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: p
    case Cr.Cir.Out.halt{_, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: p
    case Cr.Cir.Out.out_of_memory{}:
      p
    case Cr.Cir.Out.trap{}:
      p
    case Cr.Cir.Out.not_done{}:
      S.next.mono(fu1, fu2, ts, fns, Q.Cfg(X, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), h, p)

def gpost.le(o: Cr.Cir.Out, +fu1: Nat, +fu2: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat, h: N.Le(fu2, fu1),
  p: GPost(o, fu1, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, m, P, G)) ->
  GPost(o, fu2, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, m, P, G):
  match p:
    case Inl{(+k, r)}:
      Inl{(k, spost.le(o, fu1, fu2, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, S.Drop(k, gs), m, P, G, h, r))}
    case Inr{q}:
      Inr{q}

def spost.nobr(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  p: SPost.to(o, fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs2, m, P, G)) ->
  SPost.to(Cr.Cir.exec.no_br(o), fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, gs2, m, P, G):
  match o:
    case Cr.Cir.Out.next{_}: p
    case Cr.Cir.Out.br{_, _}: Unit{}
    case Cr.Cir.Out.halt{_, _}: p
    case Cr.Cir.Out.out_of_memory{}: p
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}: p

def gpost.nobr(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +K: List<&2, Wa.Wasm.Instr>, +ls1: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  p: GPost(o, fu, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, m, P, G)) ->
  GPost(Cr.Cir.exec.no_br(o), fu, ts, fns, in_func, can_oom, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, m, P, G):
  match p:
    case Inl{(+k, r)}:
      Inl{(k, spost.nobr(o, fu, ts, fns, in_func, base, oom, res, R, X, ls, K, ls1, a, n, loc, callers, pg, lm, gs, S.Drop(k, gs), m, P, G, r))}
    case Inr{q}:
      Inr{q}

# Expression well-formedness bridge & register set helpers
# --------------------------------------------------------

def vok.to.eok(+in_func: Bool, e: Cr.Cir.Expr, +R: Nat, +ok: {V.ok.expr.in(in_func, e, R) == True{} : Bool}) -> {E.ok.expr(e, R) == True{} : Bool}:
  match e:
    case Cr.Cir.Expr.const{_}: {==}
    case Cr.Cir.Expr.get{_}: ok
    case Cr.Cir.Expr.op{_, +a, +b}:
      +ea = vok.to.eok(in_func, a, R, I.and.l(V.ok.expr.in(in_func, a, R), V.ok.expr.in(in_func, b, R), ok))
      +eb = vok.to.eok(in_func, b, R, I.and.r(V.ok.expr.in(in_func, a, R), V.ok.expr.in(in_func, b, R), ok))
      %Equal.sym(Bool, E.ok.expr(a, R), True{}, ea) : {Bool.and(_, E.ok.expr(b, R)) == True{} : Bool}
      eb
    case Cr.Cir.Expr.eqz{a}:
      vok.to.eok(in_func, a, R, ok)
    case Cr.Cir.Expr.field{+k, +c}:
      +ek = I.and.l(Nat.is_le(k, 3n), V.ok.expr.in(in_func, c, R), ok)
      +ec = vok.to.eok(in_func, c, R, I.and.r(Nat.is_le(k, 3n), V.ok.expr.in(in_func, c, R), ok))
      %Equal.sym(Bool, Nat.is_le(k, 3n), True{}, ek) : {Bool.and(_, E.ok.expr(c, R)) == True{} : Bool}
      ec
    case Cr.Cir.Expr.byte{+i}:
      vok.to.eok(in_func, i, R, I.and.r(Bool.not(in_func), V.ok.expr.in(in_func, i, R), ok))
    case Cr.Cir.Expr.size{}: {==}

def vok.to.eoks(+in_func: Bool, es: List<&2, Cr.Cir.Expr>, +R: Nat, +ok: {V.ok.exprs(in_func, es, R) == True{} : Bool}) ->
  {E.ok.exprs(es, R) == True{} : Bool}:
  match es:
    case Nil{}: {==}
    case Con{+e, +rest}:
      +ee = vok.to.eok(in_func, e, R, I.and.l(V.ok.expr.in(in_func, e, R), V.ok.exprs(in_func, rest, R), ok))
      +er = vok.to.eoks(in_func, rest, R, I.and.r(V.ok.expr.in(in_func, e, R), V.ok.exprs(in_func, rest, R), ok))
      %Equal.sym(Bool, E.ok.expr(e, R), True{}, ee) : {Bool.and(_, E.ok.exprs(rest, R)) == True{} : Bool}
      er

def set.len(xs: List<&2, U32>, r: Nat, +v: U32) -> {List.length(&2, U32, List.set(&2, U32, xs, r, v)) == List.length(&2, U32, xs) : Nat}:
  match xs r:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{_, t} 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.set(&2, U32, t, p, v)), List.length(&2, U32, t), set.len(t, p, v))

# setting register r in loc preserves StmtLoc and updates rg -> List.set(rg, r, v)
def loc.set.hl(in_func: Bool, +base: U32, +r: Nat, +v: U32, +a: U32, +n: U32, +on: U32, +R: Nat, +MX: U32,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc)) ->
  StmtLoc(in_func, base, a, n, on, R, List.set(&2, U32, rg, r, v), List.set(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r)), v)):
  match in_func:
    case False{}:
      (+eb, (+hlen, (+nx0, (+t, (+nd, (+ad, +el)))))) = hl
      +le = N.le_trans(8n+r, 8n+R, U32.to_nat(MX), N.weaken(r, R, M.lt_le(r, R, hr)), hR)
      +eidx = Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(base, r)), U32.to_nat(U32.from_nat(8n+r)), 8n+r,
        Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(base, r)), U32.to_nat(Cr.Cir.l.of(8, r)), U32.to_nat(U32.from_nat(8n+r)),
          Equal.cong(U32, Nat, z => U32.to_nat(Cr.Cir.l.of(z, r)), base, 8, eb),
          Equal.cong(U32, Nat, z => U32.to_nat(z), Cr.Cir.l.of(8, r), U32.from_nat(8n+r), E.add8(r))),
        M.tofrom(8n+r, MX, le))
      +eq = {(%Equal.sym(List<&2, U32>, loc, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), el) :
          {List.set(&2, U32, _, U32.to_nat(Cr.Cir.l.of(base, r)), v) == Q.Loc(a, n, 2, nx0, on, t, nd, ad, List.set(&2, U32, rg, r, v)) : List<&2, U32>};
        %Equal.sym(Nat, U32.to_nat(Cr.Cir.l.of(base, r)), 8n+r, eidx) :
          {List.set(&2, U32, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), _, v) == Q.Loc(a, n, 2, nx0, on, t, nd, ad, List.set(&2, U32, rg, r, v)) : List<&2, U32>};
        {==}) : {List.set(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r)), v) == Q.Loc(a, n, 2, nx0, on, t, nd, ad, List.set(&2, U32, rg, r, v)) : List<&2, U32>}}
      (eb, (Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, rg, r, v)), List.length(&2, U32, rg), R, set.len(rg, r, v), hlen),
        (nx0, (t, (nd, (ad, eq))))))
    case True{}:
      (+eb, (+hlen, +el)) = hl
      +le = N.le_trans(r, 8n+R, U32.to_nat(MX), N.le_trans(r, R, 8n+R, N.weaken(r, R, M.lt_le(r, R, hr)), N.le_add_l(8n, R)), hR)
      +eidx = Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(base, r)), U32.to_nat(U32.from_nat(r)), r,
        Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(base, r)), U32.to_nat(Cr.Cir.l.of(0, r)), U32.to_nat(U32.from_nat(r)),
          Equal.cong(U32, Nat, z => U32.to_nat(Cr.Cir.l.of(z, r)), base, 0, eb),
          Equal.cong(U32, Nat, z => U32.to_nat(z), Cr.Cir.l.of(0, r), U32.from_nat(r), E.add0(r))),
        M.tofrom(r, MX, le))
      +eq = {(%Equal.sym(List<&2, U32>, loc, rg, el) :
          {List.set(&2, U32, _, U32.to_nat(Cr.Cir.l.of(base, r)), v) == List.set(&2, U32, rg, r, v) : List<&2, U32>};
        %Equal.sym(Nat, U32.to_nat(Cr.Cir.l.of(base, r)), r, eidx) :
          {List.set(&2, U32, rg, _, v) == List.set(&2, U32, rg, r, v) : List<&2, U32>};
        {==}) : {List.set(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r)), v) == List.set(&2, U32, rg, r, v) : List<&2, U32>}}
      (eb, (Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, rg, r, v)), List.length(&2, U32, rg), R, set.len(rg, r, v), hlen), eq))

# Deterministic step count for OOM exit
def oom.steps(in_func: Bool, oom: List<&2, U32>) -> Nat:
  match in_func:
    case False{}: 6n
    case True{}: Nat.add(1n, Nat.add(List.length(&2, U32, oom), 2n))

def oom.exit.func(oom: List<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +cf: Wa.Wasm.Frame, +rest: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  +ecal: {callers == Con{cf, rest} : List<&2, Wa.Wasm.Frame>},
  +hne: {Bool.not(List.is_empty(&2, U32, oom)) == True{} : Bool}, +hok: {V.ok.oom(oom, res) == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [Wa.Wasm.Label{res, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(1n+d)) == 1n+d : Nat}) ->
  {S.msteps(Nat.add(1n, Nat.add(List.length(&2, U32, oom), 2n)), ts, fns, Q.Cfg(Con{Cr.Cir.code.oom(oom, d), K}, ls, res, [], loc, callers, M)) == S.mstep.of(Wa.Wasm.Step.done{oom, M}, callers) : S.MStep}:
  match oom:
    case Nil{}:
      Empty.absurd({S.msteps(3n, ts, fns, Q.Cfg(Con{Cr.Cir.code.oom(Nil{}, d), K}, ls, res, [], loc, callers, M)) == S.mstep.of(Wa.Wasm.Step.done{Nil{}, M}, callers) : S.MStep},
        ft(hne))
    case Con{+x, +xs}:
      +hlen = V.nat.eq_of_is_eq(1n+List.length(&2, U32, xs), res, I.and.r(U32.is_zero(x), Nat.is_eq(1n+List.length(&2, U32, xs), res), hok))
      %Equal.sym(List<&2, Wa.Wasm.Frame>, callers, Con{cf, rest}, ecal) :
        {S.msteps(Nat.add(1n, Nat.add(1n+List.length(&2, U32, xs), 2n)), ts, fns,
          Q.Cfg(Con{Cr.Cir.code.oom(Con{x, xs}, d), K}, ls, res, [], loc, _, M)) == S.mstep.of(Wa.Wasm.Step.done{Con{x, xs}, M}, _) : S.MStep}
      A.oom.func.steps(ts, fns, x, xs, d, K, ls, res, loc, cf, rest, M, hlen, hL, ej)

# Unified OOM exit steps for both run and helper functions
def oom.exit.steps(in_func: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +on: U32, +R: Nat, +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(1n+d)) == 1n+d : Nat}) ->
  {S.msteps(oom.steps(in_func, oom), ts, fns, Q.Cfg(Con{Cr.Cir.code.oom(oom, d), K}, ls, res, [], loc, callers, M)) == OomStep(in_func, oom, callers, M) : S.MStep}:
  match in_func:
    case False{}:
      (_, (+eom, (+eres, +ecal))) = hF
      (_, (_, (+nx0, (+t, (+nd, (+ad, +el)))))) = hl
      %Equal.sym(List<&2, U32>, oom, Nil{}, eom) :
        {S.msteps(6n, ts, fns, Q.Cfg(Con{Cr.Cir.code.oom(_, d), K}, ls, res, [], loc, callers, M)) == S.MStep.done{[1], M} : S.MStep}
      %Equal.sym(Nat, res, 1n, eres) :
        {S.msteps(6n, ts, fns, Q.Cfg(Con{Cr.Cir.code.exit(1, d), K}, ls, _, [], loc, callers, M)) == S.MStep.done{[1], M} : S.MStep}
      %Equal.sym(List<&2, Wa.Wasm.Frame>, callers, Nil{}, ecal) :
        {S.msteps(6n, ts, fns, Q.Cfg(Con{Cr.Cir.code.exit(1, d), K}, ls, 1n, [], loc, _, M)) == S.MStep.done{[1], M} : S.MStep}
      %Equal.sym(List<&2, U32>, loc, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), el) :
        {S.msteps(6n, ts, fns, Q.Cfg(Con{Cr.Cir.code.exit(1, d), K}, ls, 1n, [], _, Nil{}, M)) == S.MStep.done{[1], M} : S.MStep}
      A.exit1.steps(ts, fns, d, K, ls, hL, ej, a, n, 2, nx0, on, t, nd, ad, rg, M)
    case True{}:
      (+ec, (+hok, (+cf, (+rest, +ecal)))) = hF
      +hne = Equal.trans(Bool, Bool.not(List.is_empty(&2, U32, oom)), can_oom, True{}, Equal.sym(Bool, can_oom, Bool.not(List.is_empty(&2, U32, oom)), ec), hco)
      oom.exit.func(oom, ts, fns, res, d, K, ls, loc, callers, cf, rest, M, ecal, hne, hok, hL, ej)

# check_oom on local r after setting it to 0 -> OomStep
def check_oom.of(+in_func: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +on: U32, +R: Nat, +MX: U32, +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  eg: {List.get(&2, U32, rg, r) == Some{0} : Maybe<&2, U32>}) ->
  {S.msteps(Nat.add(5n, oom.steps(in_func, oom)), ts, fns, Q.Cfg(Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K), ls, res, [], loc, callers, M)) == OomStep(in_func, oom, callers, M) : S.MStep}:
  +eloc = sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl)
  +elg = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r))), List.get(&2, U32, rg, r), Some{0},
    E.loc.get(in_func, base, a, n, rg, loc, eloc, r, R, MX, hr, hR), eg)
  +C0 = Q.Cfg(Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K), ls, res, [], loc, callers, M)
  +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
  +C1 = Q.Cfg([Cr.Cir.code.oom(oom, 1n+d)], LS, res, [], loc, callers, M)
  +e01 = A.check_oom.z(ts, fns, Cr.Cir.l.of(base, r), oom, d, K, ls, res, loc, callers, M, elg)
  +eo = oom.exit.steps(in_func, ts, fns, can_oom, base, oom, res, 1n+d, [], LS, a, n, on, R, rg, loc, callers, M, hF, hco, hl, hL, ej)
  S.steps.then(5n, oom.steps(in_func, oom), ts, fns, C0, C1, OomStep(in_func, oom, callers, M), e01, eo)

# Depth arithmetic helpers
# ------------------------

def dep.seq.l(+d: Nat, +x: Nat, +y: Nat, +MD: U32, h: N.Le(Nat.add(d, Nat.add(x, y)), U32.to_nat(MD))) -> N.Le(Nat.add(d, x), U32.to_nat(MD)):
  N.le_trans(Nat.add(d, x), Nat.add(Nat.add(d, x), y), U32.to_nat(MD), N.le_add_r(Nat.add(d, x), y),
    N.le_rw_l(Nat.add(d, Nat.add(x, y)), Nat.add(Nat.add(d, x), y), U32.to_nat(MD),
      Equal.sym(Nat, Nat.add(Nat.add(d, x), y), Nat.add(d, Nat.add(x, y)), Z.add.assoc(d, x, y)), h))

def dep.seq.r(+d: Nat, +x: Nat, +y: Nat, +MD: U32, h: N.Le(Nat.add(d, Nat.add(x, y)), U32.to_nat(MD))) -> N.Le(Nat.add(d, y), U32.to_nat(MD)):
  dep.seq.l(d, y, x, MD, N.le_rw_l(Nat.add(d, Nat.add(x, y)), Nat.add(d, Nat.add(y, x)), U32.to_nat(MD),
    Equal.cong(Nat, Nat, z => Nat.add(d, z), Nat.add(x, y), Nat.add(y, x), Z.add.comm(x, y)), h))

def dep.one(+d: Nat, +x: Nat, +MD: U32, h: N.Le(Nat.add(d, 1n+x), U32.to_nat(MD))) -> N.Le(Nat.add(1n+d, x), U32.to_nat(MD)):
  N.le_rw_l(Nat.add(d, 1n+x), 1n+Nat.add(d, x), U32.to_nat(MD), N.add_succ_r(d, x), h)

def dep.two(+d: Nat, +x: Nat, +MD: U32, h: N.Le(Nat.add(d, 2n+x), U32.to_nat(MD))) -> N.Le(Nat.add(2n+d, x), U32.to_nat(MD)):
  dep.one(1n+d, x, MD, dep.one(d, 1n+x, MD, h))

def dep.if.t(+d: Nat, +x: Nat, +y: Nat, +MD: U32, h: N.Le(Nat.add(d, 2n+Nat.add(x, y)), U32.to_nat(MD))) -> N.Le(Nat.add(2n+d, x), U32.to_nat(MD)):
  dep.seq.l(2n+d, x, y, MD, dep.two(d, Nat.add(x, y), MD, h))

def dep.if.e(+d: Nat, +x: Nat, +y: Nat, +MD: U32, h: N.Le(Nat.add(d, 2n+Nat.add(x, y)), U32.to_nat(MD))) -> N.Le(Nat.add(1n+d, y), U32.to_nat(MD)):
  N.weaken(Nat.add(1n+d, y), U32.to_nat(MD), dep.seq.r(2n+d, x, y, MD, dep.two(d, Nat.add(x, y), MD, h)))

def dep.k2(+d: Nat, +MD: U32, h: N.Le(Nat.add(d, 2n), U32.to_nat(MD))) -> {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat}:
  M.tofrom(2n+d, MD, N.le_rw_l(Nat.add(d, 2n), 2n+d, U32.to_nat(MD), Z.add.comm(d, 2n), h))

def dep.k1(+d: Nat, +MD: U32, h: N.Le(Nat.add(d, 2n), U32.to_nat(MD))) -> {U32.to_nat(U32.from_nat(1n+d)) == 1n+d : Nat}:
  M.tofrom(1n+d, MD, N.weaken(1n+d, U32.to_nat(MD), N.le_rw_l(Nat.add(d, 2n), 2n+d, U32.to_nat(MD), Z.add.comm(d, 2n), h)))

# Simple statements: set, store, release
# --------------------------------------

def set.of(+fu: Nat, mv: Maybe<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat, +e: Cr.Cir.Expr,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +oke: {E.ok.expr(e, R) == True{} : Bool},
  +ev: {Cr.Cir.eval.in(in_func, e, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mv : Maybe<&2, U32>}) ->
  GPost(Cr.Cir.exec.set(r, mv, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.set{r, e}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match mv:
    case None{}:
      Inl{(0n, Unit{})}
    case Some{+v}:
      +hlen = sloc.len(in_func, base, a, n, on, R, rg, loc, hl)
      +hblt = {(%Equal.sym(Nat, List.length(&2, U32, rg), R, hlen) : {Nat.is_lt(r, _) == True{} : Bool}; hr) :
        {Nat.is_lt(r, List.length(&2, U32, rg)) == True{} : Bool}}
      +M = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +Ks = {Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), K} : List<&2, Wa.Wasm.Instr>}
      +ex = E.sim.expr(e, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v, ev, R, MX, oke, hR,
        ts, fns, Ks, ls, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
      +loc2 = List.set(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r)), v)
      +hl2 = loc.set.hl(in_func, base, r, v, a, n, on, R, MX, rg, loc, hr, hR, hl)
      +eq = S.steps.then(E.cost(e), 1n, ts, fns, Q.Cfg(Cr.Cir.code.expr(base, e, Ks), ls, res, [], loc, callers, M),
        Q.Cfg(Ks, ls, res, [v], loc, callers, M), Q.Cfg(K, ls, res, [], loc2, callers, M), ex, {==})
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, rg)), True{}, hblt) :
        GPost(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, rg, r, v), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, in_func, can_oom, base, oom, res, R,
          Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.set{r, e}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      Inl{(0n, (Nat.add(E.cost(e), 1n), (loc2, (m, (eq, (hl2, hI))))))}

def store.if(+fu: Nat, b: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +k: Nat, +c: Cr.Cir.Expr, +v: Cr.Cir.Expr, +i: U32, +x: U32,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +okc: {E.ok.expr(c, R) == True{} : Bool}, +okv: {E.ok.expr(v, R) == True{} : Bool},
  +evc: {Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{i} : Maybe<&2, U32>},
  +evv: {Cr.Cir.eval.in(in_func, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{x} : Maybe<&2, U32>},
  +eb: {Cr.Cir.is_cell(i, im, fi, nx) == b : Bool}) ->
  SPost(Cr.Cir.exec.store.if(b, k, i, x, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, in_func, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.store{k, c, v}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match b:
    case False{}: Unit{}
    case True{}:
      +o = U32.shln(U32.from_nat(k), 2n)
      +Ks = {Con{Wa.Wasm.Instr.store{o}, K} : List<&2, Wa.Wasm.Instr>}
      +Kv = Cr.Cir.code.expr(base, v, Ks)
      +Ka = Cr.Cir.code.at(Kv)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +m2 = Wa.Wasm.write32(m, Q.at.f(i, k), x)
      +eloc = sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl)
      +C0 = Q.Cfg(Cr.Cir.code.expr(base, c, Ka), ls, res, [], loc, callers, M0)
      +C1 = Q.Cfg(Ka, ls, res, [i], loc, callers, M0)
      +C2 = Q.Cfg(Kv, ls, res, [Cr.Cir.at(i)], loc, callers, M0)
      +C3 = Q.Cfg(Ks, ls, res, [x, Cr.Cir.at(i)], loc, callers, M0)
      +C4 = Q.Cfg(K, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m2})
      +e1 = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, i, evc, R, MX, okc, hR, ts, fns, Ka, ls, res, [], P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +e2 = E.at.steps(ts, fns, i, Kv, ls, res, [], loc, callers, M0)
      +e3 = E.sim.expr(v, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, x, evv, R, MX, okv, hR, ts, fns, Ks, ls, res, [Cr.Cir.at(i)], P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +hin = Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, k, eb, hk)
      +e4 = F.store.step(ts, fns, o, Cr.Cir.at(i), x, K, ls, res, [], loc, callers, pg, lm, gs, m, hin)
      +eq = S.steps.then(E.cost(c), Nat.add(2n, Nat.add(E.cost(v), 1n)), ts, fns, C0, C1, C4, e1,
        S.steps.then(2n, Nat.add(E.cost(v), 1n), ts, fns, C1, C2, C4, e2, S.steps.then(E.cost(v), 1n, ts, fns, C2, C3, C4, e3, e4)))
      (Nat.add(E.cost(c), Nat.add(2n, Nat.add(E.cost(v), 1n))), (loc, (m2, (eq, (hl, F.inv.store(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, k, x, hk, eb))))))

def store.of(+fu: Nat, mc: Maybe<&2, U32>, mv: Maybe<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +k: Nat, +c: Cr.Cir.Expr, +v: Cr.Cir.Expr,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +okc: {E.ok.expr(c, R) == True{} : Bool}, +okv: {E.ok.expr(v, R) == True{} : Bool},
  +evc: {Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mc : Maybe<&2, U32>},
  +evv: {Cr.Cir.eval.in(in_func, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mv : Maybe<&2, U32>}) ->
  SPost(Cr.Cir.exec.store(k, mc, mv, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, in_func, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.store{k, c, v}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match mc mv:
    case Some{+i} Some{+x}:
      store.if(fu, Cr.Cir.is_cell(i, im, fi, nx), ts, fns, in_func, base, oom, res, k, c, v, i, x, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on,
        d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG, hk, okc, okv, evc, evv, {==})
    case Some{_} None{}: Unit{}
    case None{} _: Unit{}

def release.if(+fu: Nat, b: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +c: Cr.Cir.Expr, +i: U32,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okc: {E.ok.expr(c, R) == True{} : Bool},
  +evc: {Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{i} : Maybe<&2, U32>},
  +eb: {Bool.and(Bool.not(U32.is_zero(i)), Cr.Cir.is_cell(i, im, fi, nx)) == b : Bool}) ->
  SPost(Cr.Cir.exec.release.if(b, i, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, in_func, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.release{c}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match b:
    case False{}: Unit{}
    case True{}:
      +hc = I.and.r(Bool.not(U32.is_zero(i)), Cr.Cir.is_cell(i, im, fi, nx), eb)
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +h0 = Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, 0n, hc, {==})
      +h1 = Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, 1n, hc, {==})
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hI1 = F.inv.store(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, 0n, 46, {==}, hc)
      +efr1 = Q.inv.free(P, G, a, n, Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cl, i), 46)), fr, nx, fi, im, pg, lm, inp, ou, on,
        Wa.Wasm.write32(m, Q.at.f(i, 0n), 46), hI1)
      +m3 = Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, Q.at.f(i, 0n), 46), Q.at.f(i, 1n), fr), 8, i)
      +Kc = {Con{Wa.Wasm.Instr.call{4}, K} : List<&2, Wa.Wasm.Instr>}
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +e1 = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, i, evc, R, MX, okc, hR,
        ts, fns, Kc, ls, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
      +e2 = A.fn.release.ok(ts, fns, hBI, K, ls, res, [], loc, callers, pg, lm, gs, m, i, fr, h0, h1, hin8, efr1)
      +eq = S.steps.then(E.cost(c), 15n, ts, fns, Q.Cfg(Cr.Cir.code.expr(base, c, Kc), ls, res, [], loc, callers, M0),
        Q.Cfg(Kc, ls, res, [i], loc, callers, M0), Q.Cfg(K, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m3}), e1, e2)
      (Nat.add(E.cost(c), 15n), (loc, (m3, (eq, (hl, F.inv.release(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, hc))))))

def release.of(+fu: Nat, mc: Maybe<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +c: Cr.Cir.Expr,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okc: {E.ok.expr(c, R) == True{} : Bool},
  +evc: {Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mc : Maybe<&2, U32>}) ->
  SPost(Cr.Cir.exec.release(mc, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, in_func, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.release{c}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match mc:
    case None{}: Unit{}
    case Some{+i}:
      release.if(fu, Bool.and(Bool.not(U32.is_zero(i)), Cr.Cir.is_cell(i, im, fi, nx)), ts, fns, hBI, in_func, base, oom, res, c, i,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG, okc, evc, {==})

# alloc{r} and make{r, f0, f1, f2, f3}
# ------------------------------------

# shared post-call steps: set lr, then check_oom (either v != 0 -> K, or v == 0 -> OomStep)
def after.alloc.ok(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat, +v: U32, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +on: U32, +R: Nat, +MX: U32, +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc), enz: {U32.is_zero(v) == False{} : Bool}) ->
  {S.msteps(6n, ts, fns, Q.Cfg(Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K)}, ls, res, [v], loc, callers, M)) ==
    Q.Cfg(K, ls, res, [], List.set(&2, U32, loc, U32.to_nat(Cr.Cir.l.of(base, r)), v), callers, M) : S.MStep}:
  +lr = Cr.Cir.l.of(base, r)
  +Kc = Cr.Cir.code.check_oom(lr, oom, d, K)
  +loc2 = List.set(&2, U32, loc, U32.to_nat(lr), v)
  +hl2 = loc.set.hl(in_func, base, r, v, a, n, on, R, MX, rg, loc, hr, hR, hl)
  +hlen = sloc.len(in_func, base, a, n, on, R, rg, loc, hl)
  +hlt = {(%Equal.sym(Nat, List.length(&2, U32, rg), R, hlen) : {Nat.is_lt(r, _) == True{} : Bool}; hr) :
    {Nat.is_lt(r, List.length(&2, U32, rg)) == True{} : Bool}}
  +eg = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, loc2, U32.to_nat(lr)), List.get(&2, U32, List.set(&2, U32, rg, r, v), r), Some{v},
    E.loc.get(in_func, base, a, n, List.set(&2, U32, rg, r, v), loc2, sloc.eloc(in_func, base, a, n, on, R, List.set(&2, U32, rg, r, v), loc2, hl2), r, R, MX, hr, hR),
    A.get.set(rg, r, v, hlt))
  +ene = {(%Equal.sym(Bool, U32.is_zero(v), False{}, enz) : {Bool.not(_) == True{} : Bool}; {==}) : {U32.is_ne(v, 0) == True{} : Bool}}
  +e2 = A.check_oom.nz(ts, fns, lr, v, oom, d, K, ls, res, loc2, callers, M, eg, ene)
  S.steps.then(1n, 5n, ts, fns, Q.Cfg(Con{Cr.Cir.i.set(lr), Kc}, ls, res, [v], loc, callers, M),
    Q.Cfg(Kc, ls, res, [], loc2, callers, M), Q.Cfg(K, ls, res, [], loc2, callers, M), {==}, e2)

def after.alloc.oom(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +on: U32, +R: Nat, +MX: U32, +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat}) ->
  {S.msteps(Nat.add(1n, Nat.add(5n, oom.steps(in_func, oom))), ts, fns, Q.Cfg(Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K)}, ls, res, [0], loc, callers, M)) ==
    OomStep(in_func, oom, callers, M) : S.MStep}:
  +lr = Cr.Cir.l.of(base, r)
  +Kc = Cr.Cir.code.check_oom(lr, oom, d, K)
  +loc2 = List.set(&2, U32, loc, U32.to_nat(lr), 0)
  +hl2 = loc.set.hl(in_func, base, r, 0, a, n, on, R, MX, rg, loc, hr, hR, hl)
  +hlen = sloc.len(in_func, base, a, n, on, R, rg, loc, hl)
  +hlt = {(%Equal.sym(Nat, List.length(&2, U32, rg), R, hlen) : {Nat.is_lt(r, _) == True{} : Bool}; hr) :
    {Nat.is_lt(r, List.length(&2, U32, rg)) == True{} : Bool}}
  +eo = check_oom.of(in_func, ts, fns, can_oom, base, oom, res, r, d, K, ls, a, n, on, R, MX, List.set(&2, U32, rg, r, 0), loc2, callers, M,
    hr, hR, hF, hco, hl2, hL, ej, A.get.set(rg, r, 0, hlt))
  S.steps.then(1n, Nat.add(5n, oom.steps(in_func, oom)), ts, fns, Q.Cfg(Con{Cr.Cir.i.set(lr), Kc}, ls, res, [0], loc, callers, M),
    Q.Cfg(Kc, ls, res, [], loc2, callers, M), OomStep(in_func, oom, callers, M), {==}, eo)

# helper to rewrite Cir.exec.set(r, Some{v}, st) when r < len(rg)
def exec.took.eq(+r: Nat, +v: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +R: Nat,
  hr: {Nat.is_lt(r, R) == True{} : Bool}, hlen: {List.length(&2, U32, rg) == R : Nat}) ->
  {Cr.Cir.exec.set(r, Some{v}, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) ==
    Cr.Cir.Out.next{Q.St(List.set(&2, U32, rg, r, v), cl, fr, nx, fi, im, pg, lm, inp, ou, on)} : Cr.Cir.Out}:
  +hlt = {(%Equal.sym(Nat, List.length(&2, U32, rg), R, hlen) : {Nat.is_lt(r, _) == True{} : Bool}; hr) :
    {Nat.is_lt(r, List.length(&2, U32, rg)) == True{} : Bool}}
  %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, rg)), True{}, hlt) :
    {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, rg, r, v), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) ==
      Cr.Cir.Out.next{Q.St(List.set(&2, U32, rg, r, v), cl, fr, nx, fi, im, pg, lm, inp, ou, on)} : Cr.Cir.Out}
  {==}

def alloc.pop.if(+fu: Nat, okc: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +enz: {U32.is_zero(fr) == False{} : Bool},
  +eok: {Cr.Cir.is_cell(fr, im, fi, nx) == okc : Bool}) ->
  GPost(Cr.Cir.exec.pop.if(okc, r, None{}, fr, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match okc:
    case False{}: Inl{(0n, Unit{})}
    case True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr))
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hinf = Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, fr, 1n, eok, {==})
      +enf = Q.q.field.val(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, fr, 1n, eok, {==})
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +m2 = Wa.Wasm.write32(m, 8, nf)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M2 = {Wa.Wasm.Memory{pg, lm, gs, m2} : Wa.Wasm.Memory}
      +e1 = A.fn.alloc.pop(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, fr, nf, hin8, efr, enz, hinf, enf)
      +loc2 = List.set(&2, U32, loc, U32.to_nat(lr), fr)
      +hl2 = loc.set.hl(in_func, base, r, fr, a, n, on, R, MX, rg, loc, hr, hR, hl)
      +e2 = after.alloc.ok(ts, fns, in_func, base, oom, res, r, fr, d, K, ls, a, n, on, R, MX, rg, loc, callers, M2, hr, hR, hl, enz)
      +eq = S.steps.then(18n, 6n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K1}, ls, res, [], loc, callers, M0),
        Q.Cfg(K1, ls, res, [fr], loc, callers, M2), Q.Cfg(K, ls, res, [], loc2, callers, M2), e1, e2)
      +etk = exec.took.eq(r, fr, rg, cl, nf, nx, fi, im, pg, lm, inp, ou, on, R, hr, sloc.len(in_func, base, a, n, on, R, rg, loc, hl))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Some{fr}, Q.St(rg, cl, nf, nx, fi, im, pg, lm, inp, ou, on)),
        Cr.Cir.Out.next{Q.St(List.set(&2, U32, rg, r, fr), cl, nf, nx, fi, im, pg, lm, inp, ou, on)}, etk) :
        GPost(_, fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      Inl{(0n, (24n, (loc2, (m2, (eq, (hl2, F.inv.write8(P, G, a, n, cl, fr, nf, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG)))))))}

def alloc.bump.grow(+fu: Nat, b3: Bool, gr: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ez: {U32.is_zero(fr) == True{} : Bool}, +hon: {U32.to_nat(on) == 0n : Nat}, +enzx: {U32.is_zero(nx) == False{} : Bool},
  +elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, +hnx: N.Le(1n+U32.to_nat(nx), P),
  +e2: {U32.is_le(A.nc(nx), pg) == False{} : Bool}, +e3: {U32.is_le(A.nc(nx), lm) == b3 : Bool}, +egr: {Wa.Wasm.grants(gs) == gr : Bool}) ->
  GPost(Cr.Cir.exec.bump.of(r, Cr.Cir.Cell.zero(), nx, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on), Cr.Cir.room.if(False{}, b3, pg, A.nc(nx))),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match b3 gr:
    case False{} _:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +hlt = A.nle.u32(A.nc(nx), pg, e2)
      +hge = A.ge.of(A.nc(nx), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nc(nx)), hlt))
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +No = Nat.add(1n, Nat.add(5n, oom.steps(in_func, oom)))
      +e1 = A.fn.alloc.bump.grow_fail(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, e2, hge, e3)
      +eo = after.alloc.oom(ts, fns, in_func, can_oom, base, oom, res, r, d, K, ls, a, n, on, R, MX, rg, loc, callers, M0, hr, hR, hF, hco, hl, hL, ej)
      Inl{(0n, (Nat.add(42n, No), (M0, S.steps.then(42n, No, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K1}, ls, res, [], loc, callers, M0),
        Q.Cfg(K1, ls, res, [0], loc, callers, M0), OomStep(in_func, oom, callers, M0), e1, eo))))}
    case True{} False{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +hlt = A.nle.u32(A.nc(nx), pg, e2)
      +hge = A.ge.of(A.nc(nx), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nc(nx)), hlt))
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M1 = {Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m} : Wa.Wasm.Memory}
      +No = Nat.add(1n, Nat.add(5n, oom.steps(in_func, oom)))
      +e1 = A.fn.alloc.bump.grow_refused(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, e2, hge, e3, egr)
      +eo = after.alloc.oom(ts, fns, in_func, can_oom, base, oom, res, r, d, K, ls, a, n, on, R, MX, rg, loc, callers, M1, hr, hR, hF, hco, hl, hL, ej)
      Inr{(hco, (Nat.add(42n, No), (M1, (0n, (S.grants.false(gs, egr), S.steps.then(42n, No, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K1}, ls, res, [], loc, callers, M0),
        Q.Cfg(K1, ls, res, [0], loc, callers, M1), OomStep(in_func, oom, callers, M1), e1, eo))))))}
    case True{} True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +hlt = A.nle.u32(A.nc(nx), pg, e2)
      +hge = A.ge.of(A.nc(nx), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nc(nx)), hlt))
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +p2 = A.nc(nx)
      +hp = N.weaken(U32.to_nat(pg), U32.to_nat(p2), hlt)
      +hpl = Z.le.of(p2, lm, e3)
      +hb = Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)
      +hpg = A.pg.ne(pg, W, hW, hb, A.pos.of.D(U32.to_nat(pg), F.b.pb16(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))
      +hI1 = A.inv.pg(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, hp, hpl)
      +hin12b = F.in.mem12(P, G, a, nx, fi, im, p2, lm, inp, on, Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1), W, hW, hG)
      +gs1 = List.drop(&2, Bool, gs, 1n)
      +m2 = Wa.Wasm.write32(m, 12, U32.inc(nx))
      +M2 = {Wa.Wasm.Memory{p2, lm, gs1, m2} : Wa.Wasm.Memory}
      +e1 = A.fn.alloc.bump.grow_ok(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, e2, hge, e3, egr, hpg, hin12b)
      +loc2 = List.set(&2, U32, loc, U32.to_nat(lr), nx)
      +hl2 = loc.set.hl(in_func, base, r, nx, a, n, on, R, MX, rg, loc, hr, hR, hl)
      +e2b = after.alloc.ok(ts, fns, in_func, base, oom, res, r, nx, d, K, ls, a, n, on, R, MX, rg, loc, callers, M2, hr, hR, hl, enzx)
      +eq = S.steps.then(47n, 6n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K1}, ls, res, [], loc, callers, M0),
        Q.Cfg(K1, ls, res, [nx], loc, callers, M2), Q.Cfg(K, ls, res, [], loc2, callers, M2), e1, e2b)
      +hroom = A.room.pb(nx, p2, P, W, hW, hP, hnx, N.le_refl(U32.to_nat(p2)))
      +hIb = A.inv.bump(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, W, hW, hP, hG, hon, hnx, hroom, hp, hpl)
      +efr0 = Y.U32.eq(fr, 0, ez)
      +hIb0 = {(%efr0 : Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), _, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m2); hIb) :
        Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m2)}
      +etk = exec.took.eq(r, nx, rg, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on, R, hr, sloc.len(in_func, base, a, n, on, R, rg, loc, hl))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Some{nx}, Q.St(rg, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on)),
        Cr.Cir.Out.next{Q.St(List.set(&2, U32, rg, r, nx), Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on)}, etk) :
        GPost(_, fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      Inl{(1n, (53n, (loc2, (m2, (eq, (hl2, hIb0))))))}

def alloc.bump.room(+fu: Nat, b2: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ez: {U32.is_zero(fr) == True{} : Bool}, +hon: {U32.to_nat(on) == 0n : Nat}, +enzx: {U32.is_zero(nx) == False{} : Bool},
  +elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, +hnx: N.Le(1n+U32.to_nat(nx), P),
  +e2: {U32.is_le(A.nc(nx), pg) == b2 : Bool}) ->
  GPost(Cr.Cir.exec.bump.of(r, Cr.Cir.Cell.zero(), nx, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on), Cr.Cir.room.if(b2, U32.is_le(A.nc(nx), lm), pg, A.nc(nx))),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match b2:
    case True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +m2 = Wa.Wasm.write32(m, 12, U32.inc(nx))
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M2 = {Wa.Wasm.Memory{pg, lm, gs, m2} : Wa.Wasm.Memory}
      +e1 = A.fn.alloc.bump.skip(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, e2)
      +loc2 = List.set(&2, U32, loc, U32.to_nat(lr), nx)
      +hl2 = loc.set.hl(in_func, base, r, nx, a, n, on, R, MX, rg, loc, hr, hR, hl)
      +e2b = after.alloc.ok(ts, fns, in_func, base, oom, res, r, nx, d, K, ls, a, n, on, R, MX, rg, loc, callers, M2, hr, hR, hl, enzx)
      +eq = S.steps.then(40n, 6n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K1}, ls, res, [], loc, callers, M0),
        Q.Cfg(K1, ls, res, [nx], loc, callers, M2), Q.Cfg(K, ls, res, [], loc2, callers, M2), e1, e2b)
      +hroom = A.room.pb(nx, pg, P, W, hW, hP, hnx, Z.le.of(A.nc(nx), pg, e2))
      +hIb = A.inv.bump(P, G, a, n, cl, fr, nx, fi, im, pg, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, hon, hnx, hroom, N.le_refl(U32.to_nat(pg)), Q.b.pg(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
      +efr0 = Y.U32.eq(fr, 0, ez)
      +hIb0 = {(%efr0 : Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), _, U32.inc(nx), fi, im, pg, lm, inp, ou, on, m2); hIb) :
        Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), 0, U32.inc(nx), fi, im, pg, lm, inp, ou, on, m2)}
      +etk = exec.took.eq(r, nx, rg, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), 0, U32.inc(nx), fi, im, pg, lm, inp, ou, on, R, hr, sloc.len(in_func, base, a, n, on, R, rg, loc, hl))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Some{nx}, Q.St(rg, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), 0, U32.inc(nx), fi, im, pg, lm, inp, ou, on)),
        Cr.Cir.Out.next{Q.St(List.set(&2, U32, rg, r, nx), Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), 0, U32.inc(nx), fi, im, pg, lm, inp, ou, on)}, etk) :
        GPost(_, fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      Inl{(0n, (46n, (loc2, (m2, (eq, (hl2, hIb0))))))}
    case False{}:
      alloc.bump.grow(fu, U32.is_le(A.nc(nx), lm), Wa.Wasm.grants(gs), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, ez, hon, enzx, elt, hnx, e2, {==}, {==})

def alloc.bump.lt(+fu: Nat, b1: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ez: {U32.is_zero(fr) == True{} : Bool}, +hon: {U32.to_nat(on) == 0n : Nat}, +enzx: {U32.is_zero(nx) == False{} : Bool},
  +e1: {U32.is_lt(nx, 268435456) == b1 : Bool}) ->
  GPost(Cr.Cir.exec.bump.if(b1, r, Cr.Cir.Cell.zero(), nx, pg, lm, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match b1:
    case False{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +No = Nat.add(1n, Nat.add(5n, oom.steps(in_func, oom)))
      +ea = A.fn.alloc.bump.hi(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, e1)
      +eo = after.alloc.oom(ts, fns, in_func, can_oom, base, oom, res, r, d, K, ls, a, n, on, R, MX, rg, loc, callers, M0, hr, hR, hF, hco, hl, hL, ej)
      Inl{(0n, (Nat.add(20n, No), (M0, S.steps.then(20n, No, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{2}, K1}, ls, res, [], loc, callers, M0),
        Q.Cfg(K1, ls, res, [0], loc, callers, M0), OomStep(in_func, oom, callers, M0), ea, eo))))}
    case True{}:
      +hnx = A.lt.sym.of(nx, 268435456, P, A.lit.P(P, W, hW, hP), e1)
      alloc.bump.room(fu, U32.is_le(A.nc(nx), pg), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, ez, hon, enzx, e1, hnx, {==})

def alloc.bump.ok(+fu: Nat, okb: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ez: {U32.is_zero(fr) == True{} : Bool},
  +eok: {Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))) == okb : Bool}) ->
  GPost(Cr.Cir.exec.bump(okb, r, Cr.Cir.Cell.zero(), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match okb:
    case False{}: Inl{(0n, Unit{})}
    case True{}:
      +hon = Equal.cong(U32, Nat, z => U32.to_nat(z), on, 0, Y.U32.eq(on, 0, I.and.l(U32.is_zero(on), Bool.not(U32.is_zero(nx)), eok)))
      +enzx = Z.not.t(U32.is_zero(nx), I.and.r(U32.is_zero(on), Bool.not(U32.is_zero(nx)), eok))
      alloc.bump.lt(fu, U32.is_lt(nx, 268435456), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, ez, hon, enzx, {==})

def sim.alloc.go(+fu: Nat, ez: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat}, +eez: {U32.is_zero(fr) == ez : Bool}) ->
  GPost(Cr.Cir.exec.take(ez, r, Cr.Cir.Cell.zero(), None{}, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match ez:
    case False{}:
      alloc.pop.if(fu, Cr.Cir.is_cell(fr, im, fi, nx), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG, hr, eez, {==})
    case True{}:
      alloc.bump.ok(fu, Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, eez, {==})

# make{r, f0, f1, f2, f3}: evaluate 4 fields, then run call 3 + set + check_oom
def make.pop.if(+fu: Nat, okc: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +enz: {U32.is_zero(fr) == False{} : Bool},
  +eok: {Cr.Cir.is_cell(fr, im, fi, nx) == okc : Bool},
  +X0: List<&2, Wa.Wasm.Instr>, +Npre: Nat,
  +epre: {S.msteps(Npre, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K)}},
      ls, res, [v3, v2, v1, v0], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}) ->
  GPost(Cr.Cir.exec.pop.if(okc, r, Some{Cr.Cir.Cell{v0, v1, v2, v3}}, fr, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match okc:
    case False{}: Inl{(0n, Unit{})}
    case True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr))
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +h0 = Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, fr, 0n, eok, {==})
      +h1 = Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, fr, 1n, eok, {==})
      +h2 = Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, fr, 2n, eok, {==})
      +h3 = Q.q.field.in(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, fr, 3n, eok, {==})
      +enf = Q.q.field.val(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, fr, 1n, eok, {==})
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +m1 = Wa.Wasm.write32(m, 8, nf)
      +m2 = Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m1, Q.at.f(fr, 0n), v0), Q.at.f(fr, 1n), v1), Q.at.f(fr, 2n), v2), Q.at.f(fr, 3n), v3)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M2 = {Wa.Wasm.Memory{pg, lm, gs, m2} : Wa.Wasm.Memory}
      +e1 = A.fn.make.pop(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, nf, hin8, efr, enz, h0, h1, h2, h3, enf)
      +loc2 = List.set(&2, U32, loc, U32.to_nat(lr), fr)
      +hl2 = loc.set.hl(in_func, base, r, fr, a, n, on, R, MX, rg, loc, hr, hR, hl)
      +e2 = after.alloc.ok(ts, fns, in_func, base, oom, res, r, fr, d, K, ls, a, n, on, R, MX, rg, loc, callers, M2, hr, hR, hl, enz)
      +eq = S.steps.then(Npre, 41n, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0),
        Q.Cfg(K, ls, res, [], loc2, callers, M2), epre,
        S.steps.then(35n, 6n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0),
          Q.Cfg(K1, ls, res, [fr], loc, callers, M2), Q.Cfg(K, ls, res, [], loc2, callers, M2), e1, e2))
      +hI1 = F.inv.write8(P, G, a, n, cl, fr, nf, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG)
      +hI2 = F.inv.set4(P, G, a, n, cl, nf, nx, fi, im, pg, lm, inp, ou, on, m1, hI1, W, hW, hP, hG, fr, v0, v1, v2, v3, eok)
      +cl2 = Cr.Cir.Cells.set(cl, fr, Cr.Cir.Cell{v0, v1, v2, v3})
      +etk = exec.took.eq(r, fr, rg, cl2, nf, nx, fi, im, pg, lm, inp, ou, on, R, hr, sloc.len(in_func, base, a, n, on, R, rg, loc, hl))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Some{fr}, Q.St(rg, cl2, nf, nx, fi, im, pg, lm, inp, ou, on)),
        Cr.Cir.Out.next{Q.St(List.set(&2, U32, rg, r, fr), cl2, nf, nx, fi, im, pg, lm, inp, ou, on)}, etk) :
        GPost(_, fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      Inl{(0n, (Nat.add(Npre, 41n), (loc2, (m2, (eq, (hl2, hI2))))))}

def make.bump.grow(+fu: Nat, b3: Bool, gr: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ez: {U32.is_zero(fr) == True{} : Bool}, +hon: {U32.to_nat(on) == 0n : Nat}, +enzx: {U32.is_zero(nx) == False{} : Bool},
  +elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, +hnx: N.Le(1n+U32.to_nat(nx), P),
  +e2: {U32.is_le(A.nc(nx), pg) == False{} : Bool}, +e3: {U32.is_le(A.nc(nx), lm) == b3 : Bool}, +egr: {Wa.Wasm.grants(gs) == gr : Bool},
  +X0: List<&2, Wa.Wasm.Instr>, +Npre: Nat,
  +epre: {S.msteps(Npre, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K)}},
      ls, res, [v3, v2, v1, v0], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}) ->
  GPost(Cr.Cir.exec.bump.of(r, Cr.Cir.Cell{v0, v1, v2, v3}, nx, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on), Cr.Cir.room.if(False{}, b3, pg, A.nc(nx))),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match b3 gr:
    case False{} _:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +LB = {[Wa.Wasm.Label{0n, None{}, A.make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
      +LC = {[v0, v1, v2, v3, fr, 0] : List<&2, U32>}
      +CF = {Con{Wa.Wasm.Frame{K1, ls, res, [], loc}, callers} : List<&2, Wa.Wasm.Frame>}
      +Km = {[Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}
      +hlt = A.nle.u32(A.nc(nx), pg, e2)
      +hge = A.ge.of(A.nc(nx), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nc(nx)), hlt))
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +No = Nat.add(1n, Nat.add(5n, oom.steps(in_func, oom)))
      +ea = A.fn.alloc.bump.grow_fail(ts, fns, hBI, Km, LB, 1n, [], LC, CF, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, e2, hge, e3)
      +em = A.fn.make.bump.oom(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, 42n, M0, hin8, efr, ez, ea)
      +eo = after.alloc.oom(ts, fns, in_func, can_oom, base, oom, res, r, d, K, ls, a, n, on, R, MX, rg, loc, callers, M0, hr, hR, hF, hco, hl, hL, ej)
      Inl{(0n, (Nat.add(Npre, Nat.add(60n, No)), (M0, S.steps.then(Npre, Nat.add(60n, No), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0), OomStep(in_func, oom, callers, M0), epre,
        S.steps.then(60n, No, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0),
          Q.Cfg(K1, ls, res, [0], loc, callers, M0), OomStep(in_func, oom, callers, M0), em, eo)))))}
    case True{} False{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +LB = {[Wa.Wasm.Label{0n, None{}, A.make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
      +LC = {[v0, v1, v2, v3, fr, 0] : List<&2, U32>}
      +CF = {Con{Wa.Wasm.Frame{K1, ls, res, [], loc}, callers} : List<&2, Wa.Wasm.Frame>}
      +Km = {[Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}
      +hlt = A.nle.u32(A.nc(nx), pg, e2)
      +hge = A.ge.of(A.nc(nx), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nc(nx)), hlt))
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M1 = {Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m} : Wa.Wasm.Memory}
      +No = Nat.add(1n, Nat.add(5n, oom.steps(in_func, oom)))
      +ea = A.fn.alloc.bump.grow_refused(ts, fns, hBI, Km, LB, 1n, [], LC, CF, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, e2, hge, e3, egr)
      +em = A.fn.make.bump.oom(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, 42n, M1, hin8, efr, ez, ea)
      +eo = after.alloc.oom(ts, fns, in_func, can_oom, base, oom, res, r, d, K, ls, a, n, on, R, MX, rg, loc, callers, M1, hr, hR, hF, hco, hl, hL, ej)
      Inr{(hco, (Nat.add(Npre, Nat.add(60n, No)), (M1, (0n, (S.grants.false(gs, egr), S.steps.then(Npre, Nat.add(60n, No), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0), OomStep(in_func, oom, callers, M1), epre,
        S.steps.then(60n, No, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0),
          Q.Cfg(K1, ls, res, [0], loc, callers, M1), OomStep(in_func, oom, callers, M1), em, eo)))))))}
    case True{} True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +LB = {[Wa.Wasm.Label{0n, None{}, A.make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
      +LC = {[v0, v1, v2, v3, fr, 0] : List<&2, U32>}
      +CF = {Con{Wa.Wasm.Frame{K1, ls, res, [], loc}, callers} : List<&2, Wa.Wasm.Frame>}
      +Km = {[Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}
      +hlt = A.nle.u32(A.nc(nx), pg, e2)
      +hge = A.ge.of(A.nc(nx), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nc(nx)), hlt))
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +p2 = A.nc(nx)
      +hp = N.weaken(U32.to_nat(pg), U32.to_nat(p2), hlt)
      +hpl = Z.le.of(p2, lm, e3)
      +hb = Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)
      +hpg = A.pg.ne(pg, W, hW, hb, A.pos.of.D(U32.to_nat(pg), F.b.pb16(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))
      +hI1 = A.inv.pg(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, hp, hpl)
      +hin12b = F.in.mem12(P, G, a, nx, fi, im, p2, lm, inp, on, Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, p2, lm, inp, ou, on, m, hI1), W, hW, hG)
      +hroom = A.room.pb(nx, p2, P, W, hW, hP, hnx, N.le_refl(U32.to_nat(p2)))
      +hIb = A.inv.bump(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, W, hW, hP, hG, hon, hnx, hroom, hp, hpl)
      +hc = A.bump.is_cell(nx, fi, im, W, hW, P, hP, Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), hnx)
      +m1 = Wa.Wasm.write32(m, 12, U32.inc(nx))
      +h0 = Q.q.field.in(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m1, hIb, W, hW, hP, hG, nx, 0n, hc, {==})
      +h1 = Q.q.field.in(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m1, hIb, W, hW, hP, hG, nx, 1n, hc, {==})
      +h2 = Q.q.field.in(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m1, hIb, W, hW, hP, hG, nx, 2n, hc, {==})
      +h3 = Q.q.field.in(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m1, hIb, W, hW, hP, hG, nx, 3n, hc, {==})
      +gs1 = List.drop(&2, Bool, gs, 1n)
      +m2 = Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m1, Q.at.f(nx, 0n), v0), Q.at.f(nx, 1n), v1), Q.at.f(nx, 2n), v2), Q.at.f(nx, 3n), v3)
      +M2 = {Wa.Wasm.Memory{p2, lm, gs1, m2} : Wa.Wasm.Memory}
      +enc = {(%Equal.sym(Bool, U32.is_zero(nx), False{}, enzx) : {Bool.not(_) == True{} : Bool}; {==}) : {U32.is_ne(nx, 0) == True{} : Bool}}
      +ea = A.fn.alloc.bump.grow_ok(ts, fns, hBI, Km, LB, 1n, [], LC, CF, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, e2, hge, e3, egr, hpg, hin12b)
      +em = A.fn.make.bump.ok(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, nx, 47n, p2, gs1, m1, hin8, efr, ez, enc, ea, h0, h1, h2, h3)
      +loc2 = List.set(&2, U32, loc, U32.to_nat(lr), nx)
      +hl2 = loc.set.hl(in_func, base, r, nx, a, n, on, R, MX, rg, loc, hr, hR, hl)
      +e2b = after.alloc.ok(ts, fns, in_func, base, oom, res, r, nx, d, K, ls, a, n, on, R, MX, rg, loc, callers, M2, hr, hR, hl, enzx)
      +eq = S.steps.then(Npre, 86n, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0), Q.Cfg(K, ls, res, [], loc2, callers, M2), epre,
        S.steps.then(80n, 6n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0),
          Q.Cfg(K1, ls, res, [nx], loc, callers, M2), Q.Cfg(K, ls, res, [], loc2, callers, M2), em, e2b))
      +hIm = A.inv.make.bump(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, W, hW, hP, hG, v0, v1, v2, v3, hon, hnx, hroom, hp, hpl)
      +efr0 = Y.U32.eq(fr, 0, ez)
      +cl2 = Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell{v0, v1, v2, v3})
      +hIm0 = {(%efr0 : Q.Inv(P, G, a, n, cl2, _, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m2); hIm) :
        Q.Inv(P, G, a, n, cl2, 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on, m2)}
      +etk = exec.took.eq(r, nx, rg, cl2, 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on, R, hr, sloc.len(in_func, base, a, n, on, R, rg, loc, hl))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Some{nx}, Q.St(rg, cl2, 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on)),
        Cr.Cir.Out.next{Q.St(List.set(&2, U32, rg, r, nx), cl2, 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on)}, etk) :
        GPost(_, fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      Inl{(1n, (Nat.add(Npre, 86n), (loc2, (m2, (eq, (hl2, hIm0))))))}

def make.bump.room(+fu: Nat, b2: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ez: {U32.is_zero(fr) == True{} : Bool}, +hon: {U32.to_nat(on) == 0n : Nat}, +enzx: {U32.is_zero(nx) == False{} : Bool},
  +elt: {U32.is_lt(nx, 268435456) == True{} : Bool}, +hnx: N.Le(1n+U32.to_nat(nx), P),
  +e2: {U32.is_le(A.nc(nx), pg) == b2 : Bool},
  +X0: List<&2, Wa.Wasm.Instr>, +Npre: Nat,
  +epre: {S.msteps(Npre, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K)}},
      ls, res, [v3, v2, v1, v0], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}) ->
  GPost(Cr.Cir.exec.bump.of(r, Cr.Cir.Cell{v0, v1, v2, v3}, nx, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on), Cr.Cir.room.if(b2, U32.is_le(A.nc(nx), lm), pg, A.nc(nx))),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match b2:
    case True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +LB = {[Wa.Wasm.Label{0n, None{}, A.make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
      +LC = {[v0, v1, v2, v3, fr, 0] : List<&2, U32>}
      +CF = {Con{Wa.Wasm.Frame{K1, ls, res, [], loc}, callers} : List<&2, Wa.Wasm.Frame>}
      +Km = {[Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}
      +hroom = A.room.pb(nx, pg, P, W, hW, hP, hnx, Z.le.of(A.nc(nx), pg, e2))
      +hIb = A.inv.bump(P, G, a, n, cl, fr, nx, fi, im, pg, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, hon, hnx, hroom, N.le_refl(U32.to_nat(pg)), Q.b.pg(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
      +hc = A.bump.is_cell(nx, fi, im, W, hW, P, hP, Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), hnx)
      +m1 = Wa.Wasm.write32(m, 12, U32.inc(nx))
      +h0 = Q.q.field.in(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, pg, lm, inp, ou, on, m1, hIb, W, hW, hP, hG, nx, 0n, hc, {==})
      +h1 = Q.q.field.in(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, pg, lm, inp, ou, on, m1, hIb, W, hW, hP, hG, nx, 1n, hc, {==})
      +h2 = Q.q.field.in(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, pg, lm, inp, ou, on, m1, hIb, W, hW, hP, hG, nx, 2n, hc, {==})
      +h3 = Q.q.field.in(P, G, a, n, Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell.zero()), fr, U32.inc(nx), fi, im, pg, lm, inp, ou, on, m1, hIb, W, hW, hP, hG, nx, 3n, hc, {==})
      +m2 = Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m1, Q.at.f(nx, 0n), v0), Q.at.f(nx, 1n), v1), Q.at.f(nx, 2n), v2), Q.at.f(nx, 3n), v3)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M2 = {Wa.Wasm.Memory{pg, lm, gs, m2} : Wa.Wasm.Memory}
      +enc = {(%Equal.sym(Bool, U32.is_zero(nx), False{}, enzx) : {Bool.not(_) == True{} : Bool}; {==}) : {U32.is_ne(nx, 0) == True{} : Bool}}
      +ea = A.fn.alloc.bump.skip(ts, fns, hBI, Km, LB, 1n, [], LC, CF, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, elt, e2)
      +em = A.fn.make.bump.ok(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, nx, 40n, pg, gs, m1, hin8, efr, ez, enc, ea, h0, h1, h2, h3)
      +loc2 = List.set(&2, U32, loc, U32.to_nat(lr), nx)
      +hl2 = loc.set.hl(in_func, base, r, nx, a, n, on, R, MX, rg, loc, hr, hR, hl)
      +e2b = after.alloc.ok(ts, fns, in_func, base, oom, res, r, nx, d, K, ls, a, n, on, R, MX, rg, loc, callers, M2, hr, hR, hl, enzx)
      +eq = S.steps.then(Npre, 79n, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0), Q.Cfg(K, ls, res, [], loc2, callers, M2), epre,
        S.steps.then(73n, 6n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0),
          Q.Cfg(K1, ls, res, [nx], loc, callers, M2), Q.Cfg(K, ls, res, [], loc2, callers, M2), em, e2b))
      +hIm = A.inv.make.bump(P, G, a, n, cl, fr, nx, fi, im, pg, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, v0, v1, v2, v3, hon, hnx, hroom, N.le_refl(U32.to_nat(pg)), Q.b.pg(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
      +efr0 = Y.U32.eq(fr, 0, ez)
      +cl2 = Cr.Cir.Cells.set(cl, nx, Cr.Cir.Cell{v0, v1, v2, v3})
      +hIm0 = {(%efr0 : Q.Inv(P, G, a, n, cl2, _, U32.inc(nx), fi, im, pg, lm, inp, ou, on, m2); hIm) :
        Q.Inv(P, G, a, n, cl2, 0, U32.inc(nx), fi, im, pg, lm, inp, ou, on, m2)}
      +etk = exec.took.eq(r, nx, rg, cl2, 0, U32.inc(nx), fi, im, pg, lm, inp, ou, on, R, hr, sloc.len(in_func, base, a, n, on, R, rg, loc, hl))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Some{nx}, Q.St(rg, cl2, 0, U32.inc(nx), fi, im, pg, lm, inp, ou, on)),
        Cr.Cir.Out.next{Q.St(List.set(&2, U32, rg, r, nx), cl2, 0, U32.inc(nx), fi, im, pg, lm, inp, ou, on)}, etk) :
        GPost(_, fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      Inl{(0n, (Nat.add(Npre, 79n), (loc2, (m2, (eq, (hl2, hIm0))))))}
    case False{}:
      make.bump.grow(fu, U32.is_le(A.nc(nx), lm), Wa.Wasm.grants(gs), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        v0, v1, v2, v3, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, ez, hon, enzx, elt, hnx, e2, {==}, {==}, X0, Npre, epre)

def make.bump.lt(+fu: Nat, b1: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ez: {U32.is_zero(fr) == True{} : Bool}, +hon: {U32.to_nat(on) == 0n : Nat}, +enzx: {U32.is_zero(nx) == False{} : Bool},
  +e1: {U32.is_lt(nx, 268435456) == b1 : Bool},
  +X0: List<&2, Wa.Wasm.Instr>, +Npre: Nat,
  +epre: {S.msteps(Npre, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K)}},
      ls, res, [v3, v2, v1, v0], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}) ->
  GPost(Cr.Cir.exec.bump.if(b1, r, Cr.Cir.Cell{v0, v1, v2, v3}, nx, pg, lm, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match b1:
    case False{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin8 = F.in.mem8(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +efr = Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +lr = Cr.Cir.l.of(base, r)
      +K1 = {Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)} : List<&2, Wa.Wasm.Instr>}
      +LB = {[Wa.Wasm.Label{0n, None{}, A.make.tail(), 0n}, Wa.Wasm.Label{1n, None{}, [], 0n}] : List<&2, Wa.Wasm.Label>}
      +LC = {[v0, v1, v2, v3, fr, 0] : List<&2, U32>}
      +CF = {Con{Wa.Wasm.Frame{K1, ls, res, [], loc}, callers} : List<&2, Wa.Wasm.Frame>}
      +Km = {[Cr.Cir.i.set(4), Cr.Cir.i.get(4), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.i.const(0), Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +No = Nat.add(1n, Nat.add(5n, oom.steps(in_func, oom)))
      +ea = A.fn.alloc.bump.hi(ts, fns, hBI, Km, LB, 1n, [], LC, CF, pg, lm, gs, m, fr, nx, hin8, efr, ez, hin12, enx, e1)
      +em = A.fn.make.bump.oom(ts, fns, hBI, K1, ls, res, [], loc, callers, pg, lm, gs, m, v0, v1, v2, v3, fr, 20n, M0, hin8, efr, ez, ea)
      +eo = after.alloc.oom(ts, fns, in_func, can_oom, base, oom, res, r, d, K, ls, a, n, on, R, MX, rg, loc, callers, M0, hr, hR, hF, hco, hl, hL, ej)
      Inl{(0n, (Nat.add(Npre, Nat.add(38n, No)), (M0, S.steps.then(Npre, Nat.add(38n, No), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0), OomStep(in_func, oom, callers, M0), epre,
        S.steps.then(38n, No, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.call{3}, K1}, ls, res, [v3, v2, v1, v0], loc, callers, M0),
          Q.Cfg(K1, ls, res, [0], loc, callers, M0), OomStep(in_func, oom, callers, M0), em, eo)))))}
    case True{}:
      +hnx = A.lt.sym.of(nx, 268435456, P, A.lit.P(P, W, hW, hP), e1)
      make.bump.room(fu, U32.is_le(A.nc(nx), pg), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        v0, v1, v2, v3, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, ez, hon, enzx, e1, hnx, {==}, X0, Npre, epre)

def make.bump.ok(+fu: Nat, okb: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ez: {U32.is_zero(fr) == True{} : Bool},
  +eok: {Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))) == okb : Bool},
  +X0: List<&2, Wa.Wasm.Instr>, +Npre: Nat,
  +epre: {S.msteps(Npre, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K)}},
      ls, res, [v3, v2, v1, v0], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}) ->
  GPost(Cr.Cir.exec.bump(okb, r, Cr.Cir.Cell{v0, v1, v2, v3}, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match okb:
    case False{}: Inl{(0n, Unit{})}
    case True{}:
      +hon = Equal.cong(U32, Nat, z => U32.to_nat(z), on, 0, Y.U32.eq(on, 0, I.and.l(U32.is_zero(on), Bool.not(U32.is_zero(nx)), eok)))
      +enzx = Z.not.t(U32.is_zero(nx), I.and.r(U32.is_zero(on), Bool.not(U32.is_zero(nx)), eok))
      make.bump.lt(fu, U32.is_lt(nx, 268435456), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        v0, v1, v2, v3, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, ez, hon, enzx, {==}, X0, Npre, epre)

def make.take(+fu: Nat, ez: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat}, +eez: {U32.is_zero(fr) == ez : Bool},
  +X0: List<&2, Wa.Wasm.Instr>, +Npre: Nat,
  +epre: {S.msteps(Npre, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, K)}},
      ls, res, [v3, v2, v1, v0], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}) ->
  GPost(Cr.Cir.exec.take(ez, r, Cr.Cir.Cell{v0, v1, v2, v3}, Some{Cr.Cir.Cell{v0, v1, v2, v3}}, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match ez:
    case False{}:
      make.pop.if(fu, Cr.Cir.is_cell(fr, im, fi, nx), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        v0, v1, v2, v3, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, eez, {==}, X0, Npre, epre)
    case True{}:
      make.bump.ok(fu, Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        v0, v1, v2, v3, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, eez, {==}, X0, Npre, epre)

def make.of(+fu: Nat, m0: Maybe<&2, U32>, m1: Maybe<&2, U32>, m2: Maybe<&2, U32>, m3: Maybe<&2, U32>,
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +hBI: A.Builtins(ts, fns),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ok0: {E.ok.expr(f0, R) == True{} : Bool}, +ok1: {E.ok.expr(f1, R) == True{} : Bool},
  +ok2: {E.ok.expr(f2, R) == True{} : Bool}, +ok3: {E.ok.expr(f3, R) == True{} : Bool},
  +ev0: {Cr.Cir.eval.in(in_func, f0, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == m0 : Maybe<&2, U32>},
  +ev1: {Cr.Cir.eval.in(in_func, f1, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == m1 : Maybe<&2, U32>},
  +ev2: {Cr.Cir.eval.in(in_func, f2, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == m2 : Maybe<&2, U32>},
  +ev3: {Cr.Cir.eval.in(in_func, f3, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == m3 : Maybe<&2, U32>}) ->
  GPost(Cr.Cir.exec.make(r, m0, m1, m2, m3, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match m0 m1 m2 m3:
    case Some{+v0} Some{+v1} Some{+v2} Some{+v3}:
      +lr = Cr.Cir.l.of(base, r)
      +Kc = {Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, K)}} : List<&2, Wa.Wasm.Instr>}
      +K3 = Cr.Cir.code.expr(base, f3, Kc)
      +K2 = Cr.Cir.code.expr(base, f2, K3)
      +K1 = Cr.Cir.code.expr(base, f1, K2)
      +X0 = Cr.Cir.code.expr(base, f0, K1)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +eloc = sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl)
      +e0 = E.sim.expr(f0, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v0, ev0, R, MX, ok0, hR, ts, fns, K1, ls, res, [], P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +e1 = E.sim.expr(f1, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v1, ev1, R, MX, ok1, hR, ts, fns, K2, ls, res, [v0], P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +e2 = E.sim.expr(f2, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v2, ev2, R, MX, ok2, hR, ts, fns, K3, ls, res, [v1, v0], P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +e3 = E.sim.expr(f3, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v3, ev3, R, MX, ok3, hR, ts, fns, Kc, ls, res, [v2, v1, v0], P, G, a, n, loc, eloc, callers, gs, m, hI, W, hW, hP, hG)
      +Npre = Nat.add(E.cost(f0), Nat.add(E.cost(f1), Nat.add(E.cost(f2), E.cost(f3))))
      +epre = S.steps.then(E.cost(f0), Nat.add(E.cost(f1), Nat.add(E.cost(f2), E.cost(f3))), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(K1, ls, res, [v0], loc, callers, M0), Q.Cfg(Kc, ls, res, [v3, v2, v1, v0], loc, callers, M0), e0,
        S.steps.then(E.cost(f1), Nat.add(E.cost(f2), E.cost(f3)), ts, fns, Q.Cfg(K1, ls, res, [v0], loc, callers, M0),
          Q.Cfg(K2, ls, res, [v1, v0], loc, callers, M0), Q.Cfg(Kc, ls, res, [v3, v2, v1, v0], loc, callers, M0), e1,
          S.steps.then(E.cost(f2), E.cost(f3), ts, fns, Q.Cfg(K2, ls, res, [v1, v0], loc, callers, M0),
            Q.Cfg(K3, ls, res, [v2, v1, v0], loc, callers, M0), Q.Cfg(Kc, ls, res, [v3, v2, v1, v0], loc, callers, M0), e2, e3)))
      make.take(fu, U32.is_zero(fr), ts, fns, hBI, in_func, can_oom, base, oom, res, r, v0, v1, v2, v3,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, ej, {==}, X0, Npre, epre)
    case None{} _ _ _: Inl{(0n, Unit{})}
    case Some{_} None{} _ _: Inl{(0n, Unit{})}
    case Some{_} Some{_} None{} _: Inl{(0n, Unit{})}
    case Some{_} Some{_} Some{_} None{}: Inl{(0n, Unit{})}

# emit{v} (run only, in_func = False)
# -----------------------------------

def emit.fin(+fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +p2: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +nx0: U32, +t: U32, +nd: U32, +ad: U32, +hlen: {List.length(&2, U32, rg) == R : Nat},
  +gs: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okv: {E.ok.expr(v, R) == True{} : Bool},
  +ev: {Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{x} : Maybe<&2, U32>}, +N0: Nat,
  +pre: {S.msteps(N0, ts, fns, Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(A.ex2(v, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, Wa.Wasm.Memory{p2, lm, gs2, m}) : S.MStep},
  +hpp: N.Le(U32.to_nat(A.nce(nx, on)), U32.to_nat(p2)), +hp: N.Le(U32.to_nat(pg), U32.to_nat(p2)), +hpl: N.Le(U32.to_nat(p2), U32.to_nat(lm)),
  +ecc: {Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(A.eb(nx, on), on)) == True{} : Bool}) ->
  SPost.to(Cr.Cir.Out.next{Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, Con{Sd.Byte.from_u32(x), ou}, U32.inc(on))},
    fu, ts, fns, False{}, 8, [], 1n, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, pg, lm, gs, gs2, m, P, G):
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +hI2 = A.inv.pg(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, hp, hpl)
  +hroom = A.room.of(A.eb(nx, on), p2, W, hW, F.w16(W, hW), hpp)
  +hb = A.pb2.le(p2, lm, G, W, hG, hpl, Q.b.lm(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
  +ev2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)),
    Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), Some{x},
    Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
      Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on)),
      A.eval.pg(False{}, v, rg, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on)), ev)
  +eE = A.emit.E5(ts, fns, v, K, ls, rg, cl, fr, nx, fi, im, p2, lm, inp, ou, on, x, ev2, R, MX, okv, hR,
    P, G, a, n, nx0, t, A.nce(nx, on), gs2, m, hI2, W, hW, hP, hG, hroom, hb)
  +b = A.eb(nx, on)
  +y = Sd.Byte.from_u32(x)
  +L2 = Q.Loc(a, n, 2, nx0, U32.inc(on), t, A.nce(nx, on), b, rg)
  +m2 = Wa.Wasm.write8(m, b, y)
  +hnx = A.lt.sym.of(nx, 268435456, P, A.lit.P(P, W, hW, hP), I.and.l(U32.is_lt(nx, 268435456), U32.is_ge(b, on), ecc))
  +hge = I.and.r(U32.is_lt(nx, 268435456), U32.is_ge(b, on), ecc)
  +eq = S.steps.then(N0, Nat.add(1n, Nat.add(E.cost(v), 5n)), ts, fns,
    Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m}),
    Q.Cfg(A.ex2(v, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), b, rg), Nil{}, Wa.Wasm.Memory{p2, lm, gs2, m}),
    Q.Cfg(K, ls, 1n, [], L2, Nil{}, Wa.Wasm.Memory{p2, lm, gs2, m2}), pre, eE)
  (Nat.add(N0, Nat.add(1n, Nat.add(E.cost(v), 5n))), (L2, (m2, (eq,
    (({==}, (hlen, (nx0, (t, (A.nce(nx, on), (b, {==})))))),
     A.inv.emit(P, G, a, n, cl, fr, nx, fi, im, pg, p2, lm, inp, ou, on, m, hI, W, hW, hP, hG, x, hp, hpl, hroom, hnx, hge))))))

def emit.AB(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +nx0: U32, +nx: U32, +on: U32, +t: U32, +nd: U32, +ad: U32, +rg: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hin12: {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}, +enx: {Y.V32(m, 12) == nx : U32},
  ecc: {Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(A.eb(nx, on), on)) == True{} : Bool}) ->
  {S.msteps(23n, ts, fns, Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Cr.Cir.code.grow(d, A.ex2(v, K)), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +L1 = Q.Loc(a, n, 2, nx0, on, t, nd, A.eb(nx, on), rg)
  +vv = U32.and(Bool.to_u32(U32.is_lt(nx, 268435456)), Bool.to_u32(U32.is_ge(A.eb(nx, on), on)))
  +C0 = Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, M0)
  +Cb = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+d)]}, Con{Wa.Wasm.Label{0n, None{}, A.ex1(v, d, K), 0n}, ls}, 1n, [vv], L1, Nil{}, M0)
  +C1 = Q.Cfg(A.ex1(v, d, K), ls, 1n, [], L1, Nil{}, M0)
  +C2 = Q.Cfg(Cr.Cir.code.grow(d, A.ex2(v, K)), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, M0)
  S.steps.then(16n, 7n, ts, fns, C0, Cb, C2, A.emit.E1(ts, fns, v, d, K, ls, a, n, 2, nx0, nx, on, t, nd, ad, rg, pg, lm, gs, m, hin12, enx),
    S.steps.then(1n, 6n, ts, fns, Cb, C1, C2, A.un.ok(ts, fns, vv, A.and.ok(U32.is_lt(nx, 268435456), U32.is_ge(A.eb(nx, on), on), ecc), d, A.ex1(v, d, K), ls, L1, M0),
      A.emit.E3(ts, fns, v, d, K, ls, a, n, 2, nx0, nx, on, t, nd, rg, M0)))

def emit.grow(+fu: Nat, b3: Bool, gr: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [RL()] : List<&2, Wa.Wasm.Label>},
  +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)), +MD: U32,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +nx0: U32, +t: U32, +nd: U32, +ad: U32, +hlen: {List.length(&2, U32, rg) == R : Nat},
  +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okv: {E.ok.expr(v, R) == True{} : Bool}, +hd: N.Le(Nat.add(d, 4n), U32.to_nat(MD)),
  +ev: {Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{x} : Maybe<&2, U32>},
  +ecc: {Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(A.eb(nx, on), on)) == True{} : Bool},
  +e2: {U32.is_le(A.nce(nx, on), pg) == False{} : Bool}, +e3: {U32.is_le(A.nce(nx, on), lm) == b3 : Bool}, +egr: {Wa.Wasm.grants(gs) == gr : Bool}) ->
  GPost(Cr.Cir.exec.emit.of(Cr.Cir.room.if(False{}, b3, pg, A.nce(nx, on)), x, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, False{}, True{}, 8, [], 1n, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, pg, lm, gs, m, P, G):
  match b3 gr:
    case False{} _:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +C0 = Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, M0)
      +C2 = Q.Cfg(Cr.Cir.code.grow(d, A.ex2(v, K)), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, M0)
      +hlt = A.nle.u32(A.nce(nx, on), pg, e2)
      +hge = A.ge.of(A.nce(nx, on), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nce(nx, on)), hlt))
      +eAB = emit.AB(ts, fns, v, d, K, ls, a, n, nx0, nx, on, t, nd, ad, rg, pg, lm, gs, m, hin12, enx, ecc)
      +eC = A.grow.fail(ts, fns, A.nce(nx, on), d, A.ex2(v, K), ls, hL, A.dep.n(d, 3n, MD, Unit{}, hd), a, n, 2, nx0, on, t, A.eb(nx, on), rg, pg, lm, gs, m, e2, e3, hge)
      Inl{(0n, (42n, (M0, S.steps.then(23n, 19n, ts, fns, C0, C2, S.MStep.done{[1], M0}, eAB, eC))))}
    case True{} False{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +C0 = Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, M0)
      +C2 = Q.Cfg(Cr.Cir.code.grow(d, A.ex2(v, K)), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, M0)
      +hlt = A.nle.u32(A.nce(nx, on), pg, e2)
      +hge = A.ge.of(A.nce(nx, on), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nce(nx, on)), hlt))
      +eAB = emit.AB(ts, fns, v, d, K, ls, a, n, nx0, nx, on, t, nd, ad, rg, pg, lm, gs, m, hin12, enx, ecc)
      +M1 = {Wa.Wasm.Memory{pg, lm, List.drop(&2, Bool, gs, 1n), m} : Wa.Wasm.Memory}
      +eC = A.grow.refused(ts, fns, A.nce(nx, on), d, A.ex2(v, K), ls, hL, A.dep.n(d, 3n, MD, Unit{}, hd), a, n, 2, nx0, on, t, A.eb(nx, on), rg, pg, lm, gs, m, e2, e3, hge, egr)
      Inr{({==}, (42n, (M1, (0n, (S.grants.false(gs, egr), S.steps.then(23n, 19n, ts, fns, C0, C2, S.MStep.done{[1], M1}, eAB, eC))))))}
    case True{} True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +C0 = Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, M0)
      +C2 = Q.Cfg(Cr.Cir.code.grow(d, A.ex2(v, K)), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, M0)
      +hlt = A.nle.u32(A.nce(nx, on), pg, e2)
      +hge = A.ge.of(A.nce(nx, on), pg, N.weaken(U32.to_nat(pg), U32.to_nat(A.nce(nx, on)), hlt))
      +eAB = emit.AB(ts, fns, v, d, K, ls, a, n, nx0, nx, on, t, nd, ad, rg, pg, lm, gs, m, hin12, enx, ecc)
      +hb = Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)
      +hpg = A.pg.ne(pg, W, hW, hb, A.pos.of.D(U32.to_nat(pg), F.b.pb16(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))
      +gs1 = List.drop(&2, Bool, gs, 1n)
      +CD = Q.Cfg(A.ex2(v, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, Wa.Wasm.Memory{A.nce(nx, on), lm, gs1, m})
      +eC = A.grow.ok(ts, fns, A.nce(nx, on), d, A.ex2(v, K), ls, a, n, 2, nx0, on, t, A.eb(nx, on), rg, pg, lm, gs, m, e2, e3, hge, hpg, egr)
      Inl{(1n, emit.fin(fu, ts, fns, v, x, rg, cl, fr, nx, fi, im, pg, A.nce(nx, on), lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, nx0, t, nd, ad, hlen,
        gs, gs1, m, hI, W, hW, hP, hG, okv, ev, 37n, S.steps.then(23n, 14n, ts, fns, C0, C2, CD, eAB, eC),
        N.le_refl(U32.to_nat(A.nce(nx, on))), N.weaken(U32.to_nat(pg), U32.to_nat(A.nce(nx, on)), hlt), Z.le.of(A.nce(nx, on), lm, e3), ecc))}

def emit.room(+fu: Nat, b2: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [RL()] : List<&2, Wa.Wasm.Label>},
  +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)), +MD: U32,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +nx0: U32, +t: U32, +nd: U32, +ad: U32, +hlen: {List.length(&2, U32, rg) == R : Nat},
  +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okv: {E.ok.expr(v, R) == True{} : Bool}, +hd: N.Le(Nat.add(d, 4n), U32.to_nat(MD)),
  +ev: {Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{x} : Maybe<&2, U32>},
  +ecc: {Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(A.eb(nx, on), on)) == True{} : Bool},
  +e2: {U32.is_le(A.nce(nx, on), pg) == b2 : Bool}) ->
  GPost(Cr.Cir.exec.emit.of(Cr.Cir.room.if(b2, U32.is_le(A.nce(nx, on), lm), pg, A.nce(nx, on)), x, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, False{}, True{}, 8, [], 1n, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, pg, lm, gs, m, P, G):
  match b2:
    case True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +C0 = Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, M0)
      +C2 = Q.Cfg(Cr.Cir.code.grow(d, A.ex2(v, K)), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, M0)
      +CD = Q.Cfg(A.ex2(v, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, A.nce(nx, on), A.eb(nx, on), rg), Nil{}, M0)
      +eC = A.grow.skip(ts, fns, A.nce(nx, on), d, A.ex2(v, K), ls, a, n, 2, nx0, on, t, A.eb(nx, on), rg, pg, lm, gs, m, e2)
      Inl{(0n, emit.fin(fu, ts, fns, v, x, rg, cl, fr, nx, fi, im, pg, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, nx0, t, nd, ad, hlen,
        gs, gs, m, hI, W, hW, hP, hG, okv, ev, 28n, S.steps.then(23n, 5n, ts, fns, C0, C2, CD,
          emit.AB(ts, fns, v, d, K, ls, a, n, nx0, nx, on, t, nd, ad, rg, pg, lm, gs, m, hin12, enx, ecc), eC),
        Z.le.of(A.nce(nx, on), pg, e2), N.le_refl(U32.to_nat(pg)), Q.b.pg(P, G, a, nx, fi, im, pg, lm, inp, on, hB), ecc))}
    case False{}:
      emit.grow(fu, U32.is_le(A.nce(nx, on), lm), Wa.Wasm.grants(gs), ts, fns, v, x, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on,
        d, K, ls, hL, R, MX, hR, MD, P, G, a, n, nx0, t, nd, ad, hlen, gs, m, hI, W, hW, hP, hG, okv, hd, ev, ecc, e2, {==}, {==})

def emit.ok(+fu: Nat, cc: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +x: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [RL()] : List<&2, Wa.Wasm.Label>},
  +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)), +MD: U32,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +nx0: U32, +t: U32, +nd: U32, +ad: U32, +hlen: {List.length(&2, U32, rg) == R : Nat},
  +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okv: {E.ok.expr(v, R) == True{} : Bool}, +hd: N.Le(Nat.add(d, 4n), U32.to_nat(MD)),
  +ev: {Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{x} : Maybe<&2, U32>},
  +ecc: {Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(A.eb(nx, on), on)) == cc : Bool}) ->
  GPost(Cr.Cir.exec.emit.if(cc, A.eb(nx, on), x, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, False{}, True{}, 8, [], 1n, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, pg, lm, gs, m, P, G):
  match cc:
    case False{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +L1 = Q.Loc(a, n, 2, nx0, on, t, nd, A.eb(nx, on), rg)
      +vv = U32.and(Bool.to_u32(U32.is_lt(nx, 268435456)), Bool.to_u32(U32.is_ge(A.eb(nx, on), on)))
      +Cb = Q.Cfg(Con{Wa.Wasm.Instr.br_if{0}, [Cr.Cir.code.exit(1, 1n+d)]}, Con{Wa.Wasm.Label{0n, None{}, A.ex1(v, d, K), 0n}, ls}, 1n, [vv], L1, Nil{}, M0)
      Inl{(0n, (23n, (M0, S.steps.then(16n, 7n, ts, fns,
        Q.Cfg(Cr.Cir.code.emit(8, v, d, K), ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, M0), Cb, S.MStep.done{[1], M0},
        A.emit.E1(ts, fns, v, d, K, ls, a, n, 2, nx0, nx, on, t, nd, ad, rg, pg, lm, gs, m, hin12, enx),
        A.un.fail(ts, fns, vv, A.and.fail(U32.is_lt(nx, 268435456), U32.is_ge(A.eb(nx, on), on), ecc), d, A.ex1(v, d, K), ls, hL,
          A.dep.n(d, 2n, MD, Unit{}, hd), a, n, 2, nx0, on, t, nd, A.eb(nx, on), rg, M0)))))}
    case True{}:
      emit.room(fu, U32.is_le(A.nce(nx, on), pg), ts, fns, v, x, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on,
        d, K, ls, hL, R, MX, hR, MD, P, G, a, n, nx0, t, nd, ad, hlen, gs, m, hI, W, hW, hP, hG, okv, hd, ev, ecc, {==})

def emit.of(+fu: Nat, mv: Maybe<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +v: Cr.Cir.Expr, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [RL()] : List<&2, Wa.Wasm.Label>},
  +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)), +MD: U32,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +nx0: U32, +t: U32, +nd: U32, +ad: U32, +hlen: {List.length(&2, U32, rg) == R : Nat},
  +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okv: {E.ok.expr(v, R) == True{} : Bool}, +hd: N.Le(Nat.add(d, 4n), U32.to_nat(MD)),
  +ev: {Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mv : Maybe<&2, U32>}) ->
  GPost(Cr.Cir.exec.emit(mv, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, False{}, True{}, 8, [], 1n, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, pg, lm, gs, m, P, G):
  match mv:
    case None{}: Inl{(0n, Unit{})}
    case Some{+x}:
      emit.ok(fu, Bool.and(U32.is_lt(nx, 268435456), U32.is_ge(A.eb(nx, on), on)), ts, fns, v, x, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on,
        d, K, ls, hL, R, MX, hR, MD, P, G, a, n, nx0, t, nd, ad, hlen, gs, m, hI, W, hW, hP, hG, okv, hd, ev, {==})

def sim.emit.in(in_func: Bool, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +v: Cr.Cir.Expr,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)), +MD: U32,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +hF: FrameOK(in_func, can_oom, oom, res, callers), +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okv: {E.ok.expr(v, R) == True{} : Bool}, +hd: N.Le(Nat.add(d, 4n), U32.to_nat(MD))) ->
  GPost(Cr.Cir.exec.emit.in(in_func, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.emit(base, v, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match in_func:
    case True{}: Inl{(0n, Unit{})}
    case False{}:
      (+eb, (+hlen, (+nx0, (+t, (+nd, (+ad, +el)))))) = hl
      (+eco, (+eom, (+eres, +ecal))) = hF
      %Equal.sym(Bool, can_oom, True{}, eco) : GPost(Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, False{}, _, base, oom, res, R, Cr.Cir.code.emit(base, v, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      %Equal.sym(U32, base, 8, eb) : GPost(Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, False{}, True{}, _, oom, res, R, Cr.Cir.code.emit(_, v, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      %Equal.sym(List<&2, U32>, oom, Nil{}, eom) : GPost(Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, False{}, True{}, 8, _, res, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      %Equal.sym(Nat, res, 1n, eres) : GPost(Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, False{}, True{}, 8, Nil{}, _, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      %Equal.sym(List<&2, U32>, loc, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), el) : GPost(Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, False{}, True{}, 8, Nil{}, 1n, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, _, callers, pg, lm, gs, m, P, G)
      %Equal.sym(List<&2, Wa.Wasm.Frame>, callers, Nil{}, ecal) : GPost(Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), fu, ts, fns, False{}, True{}, 8, Nil{}, 1n, R, Cr.Cir.code.emit(8, v, d, K), ls, K, ls, a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), _, pg, lm, gs, m, P, G)
      emit.of(fu, Cr.Cir.eval.in(False{}, v, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), ts, fns, v, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on,
        d, K, ls, hL, R, MX, hR, MD, P, G, a, n, nx0, t, nd, ad, hlen, gs, m, hI, W, hW, hP, hG, okv, hd, {==})

# halt{s} (run only, in_func = False)
# -----------------------------------

def exit.steps(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +j: Nat, +ls2: List<&2, Wa.Wasm.Label>,
  +hj: {List.drop(&2, Wa.Wasm.Label, ls2, j) == [RL()] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(j)) == j : Nat}, +L: List<&2, U32>, +M: Wa.Wasm.Memory) ->
  {S.msteps(3n, ts, fns, Q.Cfg([Wa.Wasm.Instr.br{U32.from_nat(j)}], ls2, 1n, [], L, Nil{}, M)) ==
    S.MStep.done{[Maybe.default(&2, U32, List.get(&2, U32, L, 2n), 0)], M} : S.MStep}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(j)), j, ej) :
    {S.msteps(2n, ts, fns, S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, ls2, _), 1n, [], L, M), Nil{})) ==
      S.MStep.done{[Maybe.default(&2, U32, List.get(&2, U32, L, 2n), 0)], M} : S.MStep}
  %Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, ls2, j), [RL()], hj) :
    {S.msteps(2n, ts, fns, S.mstep.of(Wa.Wasm.step.br(_, 1n, [], L, M), Nil{})) ==
      S.MStep.done{[Maybe.default(&2, U32, List.get(&2, U32, L, 2n), 0)], M} : S.MStep}
  {==}

def status.nz(b1: Bool, b2: Bool, +mem: Wa.Wasm.Memory, +f: Bool, +ou: List<&2, Word(8n)>) ->
  {Wa.Wasm.run.status(False{}, b1, b2, mem) == Cr.Cir.ended.halt(False{}, b1, b2, f, ou) : Wa.Wasm.Outcome}:
  match b1 b2:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def hok.if(b: Bool, +m2: Wa.Wasm.Bytes, +A0: U32, +on: U32, +ou: List<&2, Word(8n)>,
  rb: {Q.RB(U32.to_nat(on), m2, A0) == List.reverse(&2, Word(8n), ou) : List<&2, Word(8n)>}) ->
  {Wa.Wasm.run.output.if(b, m2, A0, on) == Cr.Cir.ended.output(b, ou) : Wa.Wasm.Outcome}:
  match b:
    case True{}:
      Equal.cong(List<&2, Word(8n)>, Wa.Wasm.Outcome, l => Wa.Wasm.Outcome.result{l}, Wa.Wasm.read.bytes(U32.to_nat(on), m2, A0),
        List.reverse(&2, Word(8n), ou),
        Equal.trans(List<&2, Word(8n)>, Wa.Wasm.read.bytes(U32.to_nat(on), m2, A0), Q.RB(U32.to_nat(on), m2, A0), List.reverse(&2, Word(8n), ou),
          F.rb.read(U32.to_nat(on), m2, A0), rb))
    case False{}: {==}

def hok.fin(+pg: U32, +lm: U32, +gs: List<&2, Bool>, +m2: Wa.Wasm.Bytes, +A0: U32, +on: U32, +ou: List<&2, Word(8n)>,
  f8: {Wa.Wasm.fits(pg, 0, 8) == True{} : Bool}, v0: {Y.V32(m2, 0) == A0 : U32}, v4: {Y.V32(m2, 4) == on : U32},
  rb: {Q.RB(U32.to_nat(on), m2, A0) == List.reverse(&2, Word(8n), ou) : List<&2, Word(8n)>}) ->
  {Wa.Wasm.run.output(Wa.Wasm.Memory{pg, lm, gs, m2}) == Cr.Cir.ended.output(Wa.Wasm.fits(pg, A0, on), ou) : Wa.Wasm.Outcome}:
  +R = Cr.Cir.ended.output(Wa.Wasm.fits(pg, A0, on), ou)
  %Equal.sym(Bool, Wa.Wasm.fits(pg, 0, 8), True{}, f8) : {Wa.Wasm.run.output.at(_, pg, m2) == R : Wa.Wasm.Outcome}
  %Equal.sym(Wa.Wasm.Peek<U32>, Wa.Wasm.read32(m2, 0), Wa.Wasm.Peek{Y.V32(m2, 0), m2}, Y.read32.eq(m2, 0)) : {Wa.Wasm.run.output.a(pg, _) == R : Wa.Wasm.Outcome}
  %Equal.sym(U32, Y.V32(m2, 0), A0, v0) : {Wa.Wasm.run.output.n(pg, _, Wa.Wasm.read32(m2, 4)) == R : Wa.Wasm.Outcome}
  %Equal.sym(Wa.Wasm.Peek<U32>, Wa.Wasm.read32(m2, 4), Wa.Wasm.Peek{Y.V32(m2, 4), m2}, Y.read32.eq(m2, 4)) : {Wa.Wasm.run.output.n(pg, A0, _) == R : Wa.Wasm.Outcome}
  %Equal.sym(U32, Y.V32(m2, 4), on, v4) : {Wa.Wasm.run.output.if(Wa.Wasm.fits(pg, A0, _), m2, A0, _) == R : Wa.Wasm.Outcome}
  hok.if(Wa.Wasm.fits(pg, A0, on), m2, A0, on, ou, rb)

def haltok0(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  HaltOK(0, nx, pg, on, ou, Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write32(Wa.Wasm.write32(m, 0, Cr.Cir.at(nx)), 4, on)}):
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +A0 = Cr.Cir.at(nx)
  +m1 = Wa.Wasm.write32(m, 0, A0)
  +m2 = Wa.Wasm.write32(m1, 4, on)
  +hb = Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)
  +h16 = F.w16(W, hW)
  +h16nx = F.inv.x16(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +f8 = F.fits.ok(pg, 0, 8, W, hW, Unit{}, N.le_trans(8n, 16n, Q.PB(pg), Unit{}, F.b.pb16(P, G, a, nx, fi, im, pg, lm, inp, on, hB)), hb)
  +v0 = Equal.trans(U32, Y.V32(m2, 0), Y.V32(m1, 0), A0, Y.V32.out32(m1, 4, on, 0, F.d04()), Y.V32.same(m, 0, A0))
  +v4 = Y.V32.same(m1, 4, on)
  +hof = Q.b.of(P, G, a, nx, fi, im, pg, lm, inp, on, hB)
  +rb = Equal.trans(List<&2, Word(8n)>, Q.RB(U32.to_nat(on), m2, A0), Q.RB(U32.to_nat(on), m1, A0), List.reverse(&2, Word(8n), ou),
    F.out.w32(U32.to_nat(on), m1, 4, on, nx, pg, P, W, hW, hP, N.le_trans(8n, 16n, W, Unit{}, h16), N.le_trans(8n, 16n, N.D(4n, U32.to_nat(nx)), Unit{}, h16nx), hof, hb),
    Equal.trans(List<&2, Word(8n)>, Q.RB(U32.to_nat(on), m1, A0), Q.RB(U32.to_nat(on), m, A0), List.reverse(&2, Word(8n), ou),
      F.out.w32(U32.to_nat(on), m, 0, A0, nx, pg, P, W, hW, hP, N.le_trans(4n, 16n, W, Unit{}, h16), N.le_trans(4n, 16n, N.D(4n, U32.to_nat(nx)), Unit{}, h16nx), hof, hb),
      Q.inv.out(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)))
  hok.fin(pg, lm, gs, m2, A0, on, ou, f8, v0, v4, rb)

def halt.z(z: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +s0: U32,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [RL()] : List<&2, Wa.Wasm.Label>},
  +MD: U32, +P: Nat, +G: Nat, +a: U32, +n: U32, +nx0: U32, +t: U32, +nd: U32, +ad: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hd: N.Le(Nat.add(d, 2n), U32.to_nat(MD)), +ez: {U32.is_zero(s0) == z : Bool}) ->
  SPost.halt(s0, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on), ts, fns,
    Con{Cr.Cir.i.block(Con{Cr.Cir.i.const(s0), Con{Cr.Cir.i.set(Cr.Cir.l.status()),
      List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(z), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}])}}), K},
    ls, 1n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, pg, lm, gs, m):
  match z:
    case False{}:
      +ej = dep.k1(d, MD, hd)
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +BR = {[Wa.Wasm.Instr.br{U32.from_nat(1n+d)}] : List<&2, Wa.Wasm.Instr>}
      +L1 = Q.Loc(a, n, s0, nx0, on, t, nd, ad, rg)
      +X = {Con{Cr.Cir.i.block(Con{Cr.Cir.i.const(s0), Con{Cr.Cir.i.set(Cr.Cir.l.status()), List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(False{}), BR)}}), K} : List<&2, Wa.Wasm.Instr>}
      +mm = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +fo = Wa.Wasm.fits(pg, Cr.Cir.at(nx), on)
      +ok = {(%Equal.sym(Bool, U32.is_zero(s0), False{}, ez) :
          {Wa.Wasm.run.status(_, U32.is_eq(s0, 1), U32.is_eq(s0, 2), mm) == Cr.Cir.ended.halt(_, U32.is_eq(s0, 1), U32.is_eq(s0, 2), fo, ou) : Wa.Wasm.Outcome};
          status.nz(U32.is_eq(s0, 1), U32.is_eq(s0, 2), mm, fo, ou)) : HaltOK(s0, nx, pg, on, ou, mm)}
      (6n, (mm, (S.steps.then(3n, 3n, ts, fns, Q.Cfg(X, ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, mm),
        Q.Cfg(BR, LS, 1n, [], L1, Nil{}, mm), S.MStep.done{[s0], mm}, {==}, exit.steps(ts, fns, 1n+d, LS, hL, ej, L1, mm)), ok)))
    case True{}:
      +ej = dep.k1(d, MD, hd)
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +BR = {[Wa.Wasm.Instr.br{U32.from_nat(1n+d)}] : List<&2, Wa.Wasm.Instr>}
      +L1 = Q.Loc(a, n, s0, nx0, on, t, nd, ad, rg)
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hb = Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)
      +p16 = F.b.pb16(P, G, a, nx, fi, im, pg, lm, inp, on, hB)
      +hin12 = F.in.mem12(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hW, hG)
      +enx = Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +A0 = Cr.Cir.at(nx)
      +R1 = {Cr.Cir.code.at([Wa.Wasm.Instr.store{0}, Cr.Cir.i.const(0), Cr.Cir.i.get(Cr.Cir.l.outn()), Wa.Wasm.Instr.store{4}, Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]) : List<&2, Wa.Wasm.Instr>}
      +R2 = {[Cr.Cir.i.const(0), Cr.Cir.i.get(Cr.Cir.l.outn()), Wa.Wasm.Instr.store{4}, Wa.Wasm.Instr.br{U32.from_nat(1n+d)}] : List<&2, Wa.Wasm.Instr>}
      +R3 = {[Wa.Wasm.Instr.store{4}, Wa.Wasm.Instr.br{U32.from_nat(1n+d)}] : List<&2, Wa.Wasm.Instr>}
      +m1 = Wa.Wasm.write32(m, 0, A0)
      +m2 = Wa.Wasm.write32(m1, 4, on)
      +X = {Con{Cr.Cir.i.block(Con{Cr.Cir.i.const(s0), Con{Cr.Cir.i.set(Cr.Cir.l.status()), List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(True{}), BR)}}), K} : List<&2, Wa.Wasm.Instr>}
      +C0 = Q.Cfg(X, ls, 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Con{Wa.Wasm.Instr.load{12}, R1}, LS, 1n, [0, 0], L1, Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})
      +C2 = Q.Cfg(R1, LS, 1n, [nx, 0], L1, Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})
      +C3 = Q.Cfg(Con{Wa.Wasm.Instr.store{0}, R2}, LS, 1n, [A0, 0], L1, Nil{}, Wa.Wasm.Memory{pg, lm, gs, m})
      +C4 = Q.Cfg(R2, LS, 1n, [], L1, Nil{}, Wa.Wasm.Memory{pg, lm, gs, m1})
      +C5 = Q.Cfg(R3, LS, 1n, [on, 0], L1, Nil{}, Wa.Wasm.Memory{pg, lm, gs, m1})
      +C6 = Q.Cfg(BR, LS, 1n, [], L1, Nil{}, Wa.Wasm.Memory{pg, lm, gs, m2})
      +mm = {Wa.Wasm.Memory{pg, lm, gs, m2} : Wa.Wasm.Memory}
      +hin0 = Z.inside.le(pg, 0, 0, 4, W, hW, Unit{}, N.le_trans(4n, 16n, Q.PB(pg), Unit{}, p16), hb)
      +hin4 = Z.inside.le(pg, 0, 4, 4, W, hW, Unit{}, N.le_trans(8n, 16n, Q.PB(pg), Unit{}, p16), hb)
      +eld = A.load.step(ts, fns, 12, 0, nx, R1, LS, 1n, [0], L1, Nil{}, pg, lm, gs, m, hin12, enx)
      +est0 = F.store.step(ts, fns, 0, 0, A0, R2, LS, 1n, [], L1, Nil{}, pg, lm, gs, m, hin0)
      +est4 = F.store.step(ts, fns, 4, 0, on, BR, LS, 1n, [], L1, Nil{}, pg, lm, gs, m1, hin4)
      +eex = exit.steps(ts, fns, 1n+d, LS, hL, ej, L1, mm)
      +eq = S.steps.then(5n, 10n, ts, fns, C0, C1, S.MStep.done{[s0], mm}, {==},
        S.steps.then(1n, 9n, ts, fns, C1, C2, S.MStep.done{[s0], mm}, eld,
          S.steps.then(2n, 7n, ts, fns, C2, C3, S.MStep.done{[s0], mm}, {==},
            S.steps.then(1n, 6n, ts, fns, C3, C4, S.MStep.done{[s0], mm}, est0,
              S.steps.then(2n, 4n, ts, fns, C4, C5, S.MStep.done{[s0], mm}, {==},
                S.steps.then(1n, 3n, ts, fns, C5, C6, S.MStep.done{[s0], mm}, est4, eex))))))
      +es0 = Y.U32.eq(s0, 0, ez)
      +ok = {(%Equal.sym(U32, s0, 0, es0) : HaltOK(_, nx, pg, on, ou, mm);
          haltok0(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, gs, m, hI, W, hW, hP, hG)) : HaltOK(s0, nx, pg, on, ou, mm)}
      (15n, (mm, (eq, ok)))

def sim.halt.in(in_func: Bool, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +s0: U32,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +R: Nat, +MD: U32, +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +hF: FrameOK(in_func, can_oom, oom, res, callers), +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hd: N.Le(Nat.add(d, 2n), U32.to_nat(MD))) ->
  GPost(Cr.Cir.exec.halt.in(in_func, s0, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, Con{Cr.Cir.code.halt(s0, d), K}, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match in_func:
    case True{}: Inl{(0n, Unit{})}
    case False{}:
      (_, (_, (+nx0, (+t, (+nd, (+ad, +el)))))) = hl
      (_, (_, (+eres, +ecal))) = hF
      %Equal.sym(Nat, res, 1n, eres) : GPost(Cr.Cir.Out.halt{s0, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)}, fu, ts, fns, False{}, can_oom, base, oom, _, R, Con{Cr.Cir.code.halt(s0, d), K}, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)
      %Equal.sym(List<&2, U32>, loc, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), el) : GPost(Cr.Cir.Out.halt{s0, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)}, fu, ts, fns, False{}, can_oom, base, oom, 1n, R, Con{Cr.Cir.code.halt(s0, d), K}, ls, K, ls, a, n, _, callers, pg, lm, gs, m, P, G)
      %Equal.sym(List<&2, Wa.Wasm.Frame>, callers, Nil{}, ecal) : GPost(Cr.Cir.Out.halt{s0, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)}, fu, ts, fns, False{}, can_oom, base, oom, 1n, R, Con{Cr.Cir.code.halt(s0, d), K}, ls, K, ls, a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), _, pg, lm, gs, m, P, G)
      Inl{(0n, halt.z(U32.is_zero(s0), ts, fns, s0, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, hL, MD, P, G, a, n, nx0, t, nd, ad, gs, m, hI, W, hW, hP, hG, hd, {==}))}

# Switches: br_table, arm, switch_end
# -----------------------------------

def pick.u32(b: Bool, +x: Nat, +y: Nat) -> {Bool.pick(U32, b, U32.from_nat(x), U32.from_nat(y)) == U32.from_nat(Bool.pick(Nat, b, x, y)) : U32}:
  match b:
    case True{}: {==}
    case False{}: {==}

def brt.match(n: Nat, +v: U32, +acc: Nat) ->
  {Wa.Wasm.br_table.target(Cr.Cir.code.iota(n, U32.from_nat(acc)), v, U32.from_nat(Nat.add(n, acc))) == U32.from_nat(Cr.Cir.br_table.target(n, v, acc)) : U32}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      +ih = brt.match(p, U32.sub(v, 1), 1n+acc)
      +ea = Equal.cong(Nat, U32, z => U32.from_nat(z), 1n+Nat.add(p, acc), Nat.add(p, 1n+acc), Equal.sym(Nat, Nat.add(p, 1n+acc), 1n+Nat.add(p, acc), N.add_succ_r(p, acc)))
      +e1 = Equal.trans(U32,
        Wa.Wasm.br_table.target(Cr.Cir.code.iota(p, U32.from_nat(1n+acc)), U32.sub(v, 1), U32.from_nat(1n+Nat.add(p, acc))),
        Wa.Wasm.br_table.target(Cr.Cir.code.iota(p, U32.from_nat(1n+acc)), U32.sub(v, 1), U32.from_nat(Nat.add(p, 1n+acc))),
        U32.from_nat(Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)),
        Equal.cong(U32, U32, z => Wa.Wasm.br_table.target(Cr.Cir.code.iota(p, U32.from_nat(1n+acc)), U32.sub(v, 1), z),
          U32.from_nat(1n+Nat.add(p, acc)), U32.from_nat(Nat.add(p, 1n+acc)), ea), ih)
      Equal.trans(U32,
        Bool.pick(U32, U32.is_zero(v), U32.from_nat(acc), Wa.Wasm.br_table.target(Cr.Cir.code.iota(p, U32.from_nat(1n+acc)), U32.sub(v, 1), U32.from_nat(1n+Nat.add(p, acc)))),
        Bool.pick(U32, U32.is_zero(v), U32.from_nat(acc), U32.from_nat(Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc))),
        U32.from_nat(Bool.pick(Nat, U32.is_zero(v), acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc))),
        Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(v), U32.from_nat(acc), z),
          Wa.Wasm.br_table.target(Cr.Cir.code.iota(p, U32.from_nat(1n+acc)), U32.sub(v, 1), U32.from_nat(1n+Nat.add(p, acc))),
          U32.from_nat(Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), e1),
        pick.u32(U32.is_zero(v), acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)))

def pick.le(b: Bool, +x: Nat, +y: Nat, +z: Nat, hx: N.Le(x, z), hy: N.Le(y, z)) -> N.Le(Bool.pick(Nat, b, x, y), z):
  match b:
    case True{}: hx
    case False{}: hy

def brt.le(n: Nat, +v: U32, +acc: Nat) -> N.Le(Cr.Cir.br_table.target(n, v, acc), Nat.add(n, acc)):
  match n:
    case 0n: N.le_refl(acc)
    case 1n+(+p):
      pick.le(U32.is_zero(v), acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), 1n+Nat.add(p, acc),
        N.le_add_l(1n+p, acc),
        N.le_rw_r(Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), Nat.add(p, 1n+acc), 1n+Nat.add(p, acc), N.add_succ_r(p, acc), brt.le(p, U32.sub(v, 1), 1n+acc)))

def br_table.target.step(t: Nat, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X0: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m), +N0: Nat,
  +eq: {S.msteps(N0, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, t), res, [], loc, Wa.Wasm.Memory{pg, lm, gs, m}), callers) : S.MStep}) ->
  SPost(Cr.Cir.exec.br_depth(t, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match t:
    case 0n:
      (N0, (loc, (m, (eq, (hl, hI)))))
    case 1n+k:
      (N0, (loc, (m, (eq, (hl, hI)))))

def br_table.of(+fu: Nat, mv: Maybe<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +e: Cr.Cir.Expr, +nt: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)), +MD: U32,
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +oke: {E.ok.expr(e, R) == True{} : Bool}, +hd: N.Le(Nat.add(d, 1n+nt), U32.to_nat(MD)),
  +ev: {Cr.Cir.eval.in(in_func, e, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mv : Maybe<&2, U32>}) ->
  GPost(Cr.Cir.exec.br_table(mv, nt, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.br_table{e, nt}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match mv:
    case None{}: Inl{(0n, Unit{})}
    case Some{+v}:
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +X0 = Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.br_table{e, nt}, d, K)
      +BT = {[Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(nt, 0), U32.from_nat(nt)}] : List<&2, Wa.Wasm.Instr>}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
      +C1 = Q.Cfg(Cr.Cir.code.expr(base, e, BT), LS, res, [], loc, callers, M0)
      +C2 = Q.Cfg(BT, LS, res, [v], loc, callers, M0)
      +t = Cr.Cir.br_table.target(nt, v, 0n)
      +ht = N.le_trans(t, nt, U32.to_nat(MD),
        N.le_rw_r(t, Nat.add(nt, 0n), nt, N.add_zero(nt), brt.le(nt, v, 0n)),
        N.le_trans(nt, Nat.add(d, 1n+nt), U32.to_nat(MD), N.weaken(nt, Nat.add(d, 1n+nt), N.le_add_l(d, 1n+nt)), hd))
      +et0 = Equal.trans(U32, Wa.Wasm.br_table.target(Cr.Cir.code.iota(nt, 0), v, U32.from_nat(nt)),
        Wa.Wasm.br_table.target(Cr.Cir.code.iota(nt, 0), v, U32.from_nat(Nat.add(nt, 0n))), U32.from_nat(t),
        Equal.cong(Nat, U32, z => Wa.Wasm.br_table.target(Cr.Cir.code.iota(nt, 0), v, U32.from_nat(z)), nt, Nat.add(nt, 0n), Equal.sym(Nat, Nat.add(nt, 0n), nt, N.add_zero(nt))),
        brt.match(nt, v, 0n))
      +et = Equal.trans(Nat, U32.to_nat(Wa.Wasm.br_table.target(Cr.Cir.code.iota(nt, 0), v, U32.from_nat(nt))), U32.to_nat(U32.from_nat(t)), t,
        Equal.cong(U32, Nat, z => U32.to_nat(z), Wa.Wasm.br_table.target(Cr.Cir.code.iota(nt, 0), v, U32.from_nat(nt)), U32.from_nat(t), et0),
        M.tofrom(t, MD, ht))
      +CE = S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, LS, t), res, [], loc, M0), callers)
      +e12 = E.sim.expr(e, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, v, ev, R, MX, oke, hR,
        ts, fns, BT, LS, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
      +e2E = {(%Equal.sym(Nat, U32.to_nat(Wa.Wasm.br_table.target(Cr.Cir.code.iota(nt, 0), v, U32.from_nat(nt))), t, et) :
          {S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, LS, _), res, [], loc, M0), callers) == CE : S.MStep}; {==}) :
        {S.msteps(1n, ts, fns, C2) == CE : S.MStep}}
      +eq = S.steps.then(1n, Nat.add(E.cost(e), 1n), ts, fns, C0, C1, CE, {==}, S.steps.then(E.cost(e), 1n, ts, fns, C1, C2, CE, e12, e2E))
      Inl{(0n, br_table.target.step(t, fu, ts, fns, in_func, base, oom, res, R, X0, K, ls, a, n, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, loc, hl, callers, gs, m, P, G, hI, Nat.add(1n, Nat.add(E.cost(e), 1n)), eq))}

def exit.br.next(t: Nat, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X0: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +rg2: List<&2, U32>, +cl2: Cr.Cir.Cells, +fr2: U32, +nx2: U32, +fi2: U32, +im2: U32, +pg2: U32, +lm2: U32,
  +inp2: List<&2, Word(8n)>, +ou2: List<&2, Word(8n)>, +on2: U32, +loc2: List<&2, U32>, +gs2: List<&2, Bool>, +m2: Wa.Wasm.Bytes,
  +hl2: StmtLoc(in_func, base, a, n, on2, R, rg2, loc2),
  +hI2: Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2), +Ntot: Nat,
  +eq: {S.msteps(Ntot, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, t), res, [], loc2, Wa.Wasm.Memory{pg2, lm2, gs2, m2}), callers) : S.MStep}) ->
  SPost.to(Cr.Cir.exec.br_depth(t, Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
    fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs2, m, P, G):
  match t:
    case 0n: (Ntot, (loc2, (m2, (eq, (hl2, hI2)))))
    case 1n+_: (Ntot, (loc2, (m2, (eq, (hl2, hI2)))))

# Exiting a block whose label is Con{Label{0n, None{}, K, 0n}, ls}: br 0 -> next{K, ls}, br (1+k) -> br{k}
def exit.br.step(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat, +rem: Nat,
  +X0: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs1: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +Xi: List<&2, Wa.Wasm.Instr>, +loci: List<&2, U32>, +pgi: U32, +lmi: U32, +mi: Wa.Wasm.Bytes, +N0: Nat,
  +e0: {S.msteps(N0, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Xi, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi}) : S.MStep},
  +erem: {U32.to_nat(U32.from_nat(rem)) == rem : Nat},
  p: SPost.to(o, fu, ts, fns, in_func, base, oom, res, R, Xi, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, [Wa.Wasm.Instr.br{U32.from_nat(rem)}], Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    a, n, loci, callers, pgi, lmi, gs1, gs2, mi, P, G)) ->
  SPost.to(Cr.Cir.exec.arm.after(o, rem), fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs2, m, P, G):
  match o:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))) = p
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          +M2 = {Wa.Wasm.Memory{pg2, lm2, gs2, m2} : Wa.Wasm.Memory}
          +C2 = Q.Cfg([Wa.Wasm.Instr.br{U32.from_nat(rem)}], LS, res, [], loc2, callers, M2)
          +CE = S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, LS, rem), res, [], loc2, M2), callers)
          +ebr = {(%Equal.sym(Nat, U32.to_nat(U32.from_nat(rem)), rem, erem) :
              {S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, LS, _), res, [], loc2, M2), callers) == CE : S.MStep}; {==}) :
            {S.msteps(1n, ts, fns, C2) == CE : S.MStep}}
          +eq2 = S.steps.then(N0, Nat.add(N2, 1n), ts, fns, C0, C1, CE, e0, S.steps.then(N2, 1n, ts, fns, C1, C2, CE, eq, ebr))
          exit.br.next(rem, fu, ts, fns, in_func, base, oom, res, R, X0, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G,
            rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, loc2, gs2, m2, hl2, hI2, Nat.add(N0, Nat.add(N2, 1n)), eq2)
    case Cr.Cir.Out.br{k, st2}:
      match k st2:
        case 0n Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))) = p
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (loc2, (m2, (S.steps.then(N0, N2, ts, fns, C0, C1,
            Q.Cfg(K, ls, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2}), e0, eq), (hl2, hI2)))))
        case 1n+k1 Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))) = p
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (loc2, (m2, (S.steps.then(N0, N2, ts, fns, C0, C1,
            S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, ls, k1), res, [], loc2, Wa.Wasm.Memory{pg2, lm2, gs2, m2}), callers), e0, eq), (hl2, hI2)))))
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          (+N2, (+mm, (eq, ok))) = p
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (mm, (S.steps.then(N0, N2, ts, fns, C0, C1, S.MStep.done{[s0], mm}, e0, eq), ok)))
    case Cr.Cir.Out.out_of_memory{}:
      (+N2, (+mm, eq)) = p
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
      (Nat.add(N0, N2), (mm, S.steps.then(N0, N2, ts, fns, C0, C1, OomStep(in_func, oom, callers, mm), e0, eq)))
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}:
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
      S.next.wrap(fu, fu, N0, ts, fns, C0, C1, N.le_add_l(N0, fu), e0, p)

def exit.block.step(o: Cr.Cir.Out, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X0: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs1: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +Xi: List<&2, Wa.Wasm.Instr>, +loci: List<&2, U32>, +pgi: U32, +lmi: U32, +mi: Wa.Wasm.Bytes, +N0: Nat,
  +e0: {S.msteps(N0, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Xi, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi}) : S.MStep},
  p: SPost.to(o, fu, ts, fns, in_func, base, oom, res, R, Xi, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, [], Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    a, n, loci, callers, pgi, lmi, gs1, gs2, mi, P, G)) ->
  SPost.to(Cr.Cir.exec.exit_block(o), fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs2, m, P, G):
  match o:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))) = p
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          +M2 = {Wa.Wasm.Memory{pg2, lm2, gs2, m2} : Wa.Wasm.Memory}
          (Nat.add(N0, Nat.add(N2, 1n)), (loc2, (m2, (S.steps.then(N0, Nat.add(N2, 1n), ts, fns, C0, C1,
            Q.Cfg(K, ls, res, [], loc2, callers, M2), e0, S.steps.then(N2, 1n, ts, fns, C1, Q.Cfg([], LS, res, [], loc2, callers, M2),
              Q.Cfg(K, ls, res, [], loc2, callers, M2), eq, {==})), (hl2, hI2)))))
    case Cr.Cir.Out.br{k, st2}:
      match k st2:
        case 0n Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))) = p
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (loc2, (m2, (S.steps.then(N0, N2, ts, fns, C0, C1,
            Q.Cfg(K, ls, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2}), e0, eq), (hl2, hI2)))))
        case 1n+k1 Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))) = p
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (loc2, (m2, (S.steps.then(N0, N2, ts, fns, C0, C1,
            S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, ls, k1), res, [], loc2, Wa.Wasm.Memory{pg2, lm2, gs2, m2}), callers), e0, eq), (hl2, hI2)))))
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          (+N2, (+mm, (eq, ok))) = p
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
          +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
          (Nat.add(N0, N2), (mm, (S.steps.then(N0, N2, ts, fns, C0, C1, S.MStep.done{[s0], mm}, e0, eq), ok)))
    case Cr.Cir.Out.out_of_memory{}:
      (+N2, (+mm, eq)) = p
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
      (Nat.add(N0, N2), (mm, S.steps.then(N0, N2, ts, fns, C0, C1, OomStep(in_func, oom, callers, mm), e0, eq)))
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}:
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
      +C1 = Q.Cfg(Xi, LS, res, [], loci, callers, Wa.Wasm.Memory{pgi, lmi, gs1, mi})
      S.next.wrap(fu, fu, N0, ts, fns, C0, C1, N.le_add_l(N0, fu), e0, p)

# Generic arm/switch_end combinators on GPost
def gpost.arm.next(ob: Cr.Cir.Out, +rem: Nat, +fu: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X0: List<&2, Wa.Wasm.Instr>, +Kb: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +loc2: List<&2, U32>, +pg2: U32, +lm2: U32, +m2: Wa.Wasm.Bytes, +k1: Nat, +N1: Nat,
  +e01: {S.msteps(Nat.add(1n, N1), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}) : S.MStep},
  +erem: {U32.to_nat(U32.from_nat(rem)) == rem : Nat},
  p2: GPost(ob, fu, ts, fns, in_func, can_oom, base, oom, res, R, Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    [Wa.Wasm.Instr.br{U32.from_nat(rem)}], Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, a, n, loc2, callers, pg2, lm2, S.Drop(k1, gs), m2, P, G)) ->
  GPost(Cr.Cir.exec.arm.after(ob, rem), fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match p2:
    case Inl{(+k2, r2)}:
      Inl{(Nat.add(k1, k2), (%Equal.sym(List<&2, Bool>, S.Drop(Nat.add(k1, k2), gs), S.Drop(k2, S.Drop(k1, gs)), S.drop.add(k1, gs, k2)) :
        SPost.to(Cr.Cir.exec.arm.after(ob, rem), fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, _, m, P, G);
        exit.br.step(ob, fu, ts, fns, in_func, base, oom, res, R, rem,
          X0, K, ls, a, n, loc, callers, pg, lm, gs, S.Drop(k1, gs), S.Drop(k2, S.Drop(k1, gs)), m, P, G, Kb, loc2, pg2, lm2, m2, Nat.add(1n, N1), e01, erem, r2)))}
    case Inr{(hco, (+N3, (+mm, (+k2, (hg, eq2)))))}:
      Inr{(hco, (Nat.add(Nat.add(1n, N1), N3), (mm, (Nat.add(k1, k2), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k1, k2)),
        List.get(&2, Bool, S.Drop(k1, gs), k2), Some{False{}}, S.get.add(k1, gs, k2), hg),
        S.steps.then(Nat.add(1n, N1), N3, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
          Q.Cfg(Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}),
          OomStep(in_func, oom, callers, mm), e01, eq2))))))}

def gpost.arm(o1: Cr.Cir.Out, run_body: Cr.Cir.State -> Cr.Cir.Out, +rem: Nat, +fu: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X0: List<&2, Wa.Wasm.Instr>, +Xi: List<&2, Wa.Wasm.Instr>, +Kb: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +e0: {S.msteps(1n, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Xi, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep},
  +erem: {U32.to_nat(U32.from_nat(rem)) == rem : Nat},
  p1: GPost(o1, fu, ts, fns, in_func, can_oom, base, oom, res, R, Xi, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    a, n, loc, callers, pg, lm, gs, m, P, G),
  kont: @rg2: List<&2, U32> -> @cl2: Cr.Cir.Cells -> @fr2: U32 -> @nx2: U32 -> @fi2: U32 -> @im2: U32 -> @pg2: U32 -> @lm2: U32 ->
    @inp2: List<&2, Word(8n)> -> @ou2: List<&2, Word(8n)> -> @on2: U32 -> @loc2: List<&2, U32> -> @m2: Wa.Wasm.Bytes -> @gs1: List<&2, Bool> ->
    StmtLoc(in_func, base, a, n, on2, R, rg2, loc2) ->
    Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2) ->
    GPost(run_body(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), fu, ts, fns, in_func, can_oom, base, oom, res, R,
      Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, [Wa.Wasm.Instr.br{U32.from_nat(rem)}], Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
      a, n, loc2, callers, pg2, lm2, gs1, m2, P, G)) ->
  GPost(Cr.Cir.exec.arm(o1, rem, run_body), fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match o1:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match p1:
            case Inr{(hco, (+N2, (+mm, (+k, (hg, eq)))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
              +C1 = Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
              Inr{(hco, (Nat.add(1n, N2), (mm, (k, (hg, S.steps.then(1n, N2, ts, fns, C0, C1, OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N1, (+loc2, (+m2, (+eq1, (hl2, hI2))))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              +C0 = Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
              +C1 = Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})
              +e01 = S.steps.then(1n, N1, ts, fns, C0, C1, Q.Cfg(Kb, LS, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}), e0, eq1)
              gpost.arm.next(run_body(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), rem, fu,
                ts, fns, in_func, can_oom, base, oom, res, R, X0, Kb, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G, loc2, pg2, lm2, m2, k1, N1, e01, erem,
                kont(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, loc2, m2, S.Drop(k1, gs), hl2, hI2))
    case Cr.Cir.Out.br{k, st2}:
      match k st2:
        case 0n Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match p1:
            case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inl{(k1, (Nat.add(1n, N2), (loc2, (m2, (S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(K, ls, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}), e0, eq), (hl2, hI2))))))}
        case 1n+k2 Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match p1:
            case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inl{(k1, (Nat.add(1n, N2), (loc2, (m2, (S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, ls, k2), res, [], loc2, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}), callers), e0, eq), (hl2, hI2))))))}
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          match p1:
            case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N2, (+mm, (eq, ok))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inl{(k1, (Nat.add(1n, N2), (mm, (S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), S.MStep.done{[s0], mm}, e0, eq), ok))))}
    case Cr.Cir.Out.out_of_memory{}:
      match p1:
        case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
            Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
        case Inl{(+k1, (+N2, (+mm, eq)))}:
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          Inl{(k1, (Nat.add(1n, N2), (mm, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
            Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))}
    case Cr.Cir.Out.trap{}: Inl{(0n, Unit{})}
    case Cr.Cir.Out.not_done{}:
      match p1:
        case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
            Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
        case Inl{(+k1, r1)}:
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          Inl{(k1, S.next.wrap(fu, fu, 1n, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
            Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), N.le_add_l(1n, fu), e0, r1))}

def gpost.switch_end.next(ob: Cr.Cir.Out, +fu: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X0: List<&2, Wa.Wasm.Instr>, +Kb: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +loc2: List<&2, U32>, +pg2: U32, +lm2: U32, +m2: Wa.Wasm.Bytes, +k1: Nat, +N1: Nat,
  +e01: {S.msteps(Nat.add(1n, N1), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}) : S.MStep},
  p2: GPost(ob, fu, ts, fns, in_func, can_oom, base, oom, res, R, Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    [], Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, a, n, loc2, callers, pg2, lm2, S.Drop(k1, gs), m2, P, G)) ->
  GPost(Cr.Cir.exec.exit_block(ob), fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match p2:
    case Inl{(+k2, r2)}:
      Inl{(Nat.add(k1, k2), (%Equal.sym(List<&2, Bool>, S.Drop(Nat.add(k1, k2), gs), S.Drop(k2, S.Drop(k1, gs)), S.drop.add(k1, gs, k2)) :
        SPost.to(Cr.Cir.exec.exit_block(ob), fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, _, m, P, G);
        exit.block.step(ob, fu, ts, fns, in_func, base, oom, res, R,
          X0, K, ls, a, n, loc, callers, pg, lm, gs, S.Drop(k1, gs), S.Drop(k2, S.Drop(k1, gs)), m, P, G, Kb, loc2, pg2, lm2, m2, Nat.add(1n, N1), e01, r2)))}
    case Inr{(hco, (+N3, (+mm, (+k2, (hg, eq2)))))}:
      Inr{(hco, (Nat.add(Nat.add(1n, N1), N3), (mm, (Nat.add(k1, k2), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k1, k2)),
        List.get(&2, Bool, S.Drop(k1, gs), k2), Some{False{}}, S.get.add(k1, gs, k2), hg),
        S.steps.then(Nat.add(1n, N1), N3, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
          Q.Cfg(Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}),
          OomStep(in_func, oom, callers, mm), e01, eq2))))))}

def gpost.switch_end(o1: Cr.Cir.Out, run_other: Cr.Cir.State -> Cr.Cir.Out, +fu: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +X0: List<&2, Wa.Wasm.Instr>, +Xi: List<&2, Wa.Wasm.Instr>, +Kb: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +e0: {S.msteps(1n, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Xi, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep},
  p1: GPost(o1, fu, ts, fns, in_func, can_oom, base, oom, res, R, Xi, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    a, n, loc, callers, pg, lm, gs, m, P, G),
  kont: @rg2: List<&2, U32> -> @cl2: Cr.Cir.Cells -> @fr2: U32 -> @nx2: U32 -> @fi2: U32 -> @im2: U32 -> @pg2: U32 -> @lm2: U32 ->
    @inp2: List<&2, Word(8n)> -> @ou2: List<&2, Word(8n)> -> @on2: U32 -> @loc2: List<&2, U32> -> @m2: Wa.Wasm.Bytes -> @gs1: List<&2, Bool> ->
    StmtLoc(in_func, base, a, n, on2, R, rg2, loc2) ->
    Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2) ->
    GPost(run_other(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), fu, ts, fns, in_func, can_oom, base, oom, res, R,
      Kb, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}, [], Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
      a, n, loc2, callers, pg2, lm2, gs1, m2, P, G)) ->
  GPost(Cr.Cir.exec.switch_end(o1, run_other), fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match o1:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match p1:
            case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N1, (+loc2, (+m2, (+eq1, (hl2, hI2))))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              +e01 = S.steps.then(1n, N1, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Kb, LS, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}), e0, eq1)
              gpost.switch_end.next(run_other(Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)), fu,
                ts, fns, in_func, can_oom, base, oom, res, R, X0, Kb, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G, loc2, pg2, lm2, m2, k1, N1, e01,
                kont(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, loc2, m2, S.Drop(k1, gs), hl2, hI2))
    case Cr.Cir.Out.br{k, st2}:
      match k st2:
        case 0n Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match p1:
            case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inl{(k1, (Nat.add(1n, N2), (loc2, (m2, (S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(K, ls, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}), e0, eq), (hl2, hI2))))))}
        case 1n+k2 Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match p1:
            case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inl{(k1, (Nat.add(1n, N2), (loc2, (m2, (S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                S.mstep.of(Wa.Wasm.step.br(List.drop(&2, Wa.Wasm.Label, ls, k2), res, [], loc2, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}), callers), e0, eq), (hl2, hI2))))))}
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          match p1:
            case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N2, (+mm, (eq, ok))))}:
              +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
              Inl{(k1, (Nat.add(1n, N2), (mm, (S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
                Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), S.MStep.done{[s0], mm}, e0, eq), ok))))}
    case Cr.Cir.Out.out_of_memory{}:
      match p1:
        case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
            Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
        case Inl{(+k1, (+N2, (+mm, eq)))}:
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          Inl{(k1, (Nat.add(1n, N2), (mm, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
            Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))}
    case Cr.Cir.Out.trap{}: Inl{(0n, Unit{})}
    case Cr.Cir.Out.not_done{}:
      match p1:
        case Inr{(hco, (+N2, (+mm, (+kb, (hg, eq)))))}:
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          Inr{(hco, (Nat.add(1n, N2), (mm, (kb, (hg, S.steps.then(1n, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
            Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), OomStep(in_func, oom, callers, mm), e0, eq))))))}
        case Inl{(+k1, r1)}:
          +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          Inl{(k1, S.next.wrap(fu, fu, 1n, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
            Q.Cfg(Xi, LS, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}), N.le_add_l(1n, fu), e0, r1))}

# Control helpers for if and while
# --------------------------------

def brif.go(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +vc: U32, ez: {U32.is_zero(vc) == False{} : Bool},
  +l: U32, +rest: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +L: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory) ->
  {S.msteps(2n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{l}, rest}}, ls, res, [vc], L, callers, M)) ==
    Q.Cfg(rest, ls, res, [], L, callers, M) : S.MStep}:
  %Equal.sym(Bool, U32.is_zero(vc), False{}, ez) :
    {S.mstep.of(Wa.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), l, rest, ls, res, [], L, M), callers) == Q.Cfg(rest, ls, res, [], L, callers, M) : S.MStep}
  {==}

def brif.br0(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +vc: U32, ez: {U32.is_zero(vc) == True{} : Bool},
  +rest: List<&2, Wa.Wasm.Instr>, +after: List<&2, Wa.Wasm.Instr>, +outer: List<&2, Wa.Wasm.Label>, +res: Nat,
  +L: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory) ->
  {S.msteps(2n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, rest}}, Con{Wa.Wasm.Label{0n, None{}, after, 0n}, outer}, res, [vc], L, callers, M)) ==
    Q.Cfg(after, outer, res, [], L, callers, M) : S.MStep}:
  %Equal.sym(Bool, U32.is_zero(vc), True{}, ez) :
    {S.mstep.of(Wa.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 0, rest, Con{Wa.Wasm.Label{0n, None{}, after, 0n}, outer}, res, [], L, M), callers) == Q.Cfg(after, outer, res, [], L, callers, M) : S.MStep}
  {==}

def brif.br1(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +vc: U32, ez: {U32.is_zero(vc) == True{} : Bool},
  +rest: List<&2, Wa.Wasm.Instr>, +l0: Wa.Wasm.Label, +after: List<&2, Wa.Wasm.Instr>, +outer: List<&2, Wa.Wasm.Label>, +res: Nat,
  +L: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory) ->
  {S.msteps(2n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, rest}}, Con{l0, Con{Wa.Wasm.Label{0n, None{}, after, 0n}, outer}}, res, [vc], L, callers, M)) ==
    Q.Cfg(after, outer, res, [], L, callers, M) : S.MStep}:
  %Equal.sym(Bool, U32.is_zero(vc), True{}, ez) :
    {S.mstep.of(Wa.Wasm.step.br_if.if(U32.is_zero(Bool.to_u32(_)), 1, rest, Con{l0, Con{Wa.Wasm.Label{0n, None{}, after, 0n}, outer}}, res, [], L, M), callers) == Q.Cfg(after, outer, res, [], L, callers, M) : S.MStep}
  {==}

def mst.code(st: S.MStep) -> List<&2, Wa.Wasm.Instr>:
  match st:
    case S.MStep.next{Con{Wa.Wasm.Frame{code, _, _, _, _}, _}, _}: code
    case _: []

def mst.labels(st: S.MStep) -> List<&2, Wa.Wasm.Label>:
  match st:
    case S.MStep.next{Con{Wa.Wasm.Frame{_, ls, _, _, _}, _}, _}: ls
    case _: []

def mst.callers(st: S.MStep) -> List<&2, Wa.Wasm.Frame>:
  match st:
    case S.MStep.next{Con{_, cs}, _}: cs
    case _: []

def ne.len(+x: Nat, e: {1n+x == x : Nat}) -> Empty:
  N.not_succ_le(x, N.le_rw_l(x, 1n+x, x, Equal.sym(Nat, 1n+x, x, e), N.le_refl(x)))

def code.ne(+i: Wa.Wasm.Instr, +K: List<&2, Wa.Wasm.Instr>, e: {Con{i, K} == K : List<&2, Wa.Wasm.Instr>}) -> Empty:
  ne.len(List.length(&2, Wa.Wasm.Instr, K),
    Equal.cong(List<&2, Wa.Wasm.Instr>, Nat, l => List.length(&2, Wa.Wasm.Instr, l), Con{i, K}, K, e))

def labels.ne(+l: Wa.Wasm.Label, +ls: List<&2, Wa.Wasm.Label>, e: {Con{l, ls} == ls : List<&2, Wa.Wasm.Label>}) -> Empty:
  ne.len(List.length(&2, Wa.Wasm.Label, ls),
    Equal.cong(List<&2, Wa.Wasm.Label>, Nat, z => List.length(&2, Wa.Wasm.Label, z), Con{l, ls}, ls, e))

def callers.ne(+f: Wa.Wasm.Frame, +cs: List<&2, Wa.Wasm.Frame>, e: {Con{f, cs} == cs : List<&2, Wa.Wasm.Frame>}) -> Empty:
  ne.len(List.length(&2, Wa.Wasm.Frame, cs),
    Equal.cong(List<&2, Wa.Wasm.Frame>, Nat, z => List.length(&2, Wa.Wasm.Frame, z), Con{f, cs}, cs, e))

def skip2(+N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +fs0: List<&2, Wa.Wasm.Frame>, +m0: Wa.Wasm.Memory, +fs1: List<&2, Wa.Wasm.Frame>, +m1: Wa.Wasm.Memory, +Yv: S.MStep, -Zv: S.MStep,
  e: {S.msteps(N0, ts, fns, S.MStep.next{fs0, m0}) == Zv : S.MStep},
  h1: {S.msteps(1n, ts, fns, S.MStep.next{fs0, m0}) == S.MStep.next{fs1, m1} : S.MStep},
  h2: {S.msteps(1n, ts, fns, S.MStep.next{fs1, m1}) == Yv : S.MStep},
  ne0: {S.MStep.next{fs0, m0} == Zv : S.MStep} -> Empty,
  ne1: {S.MStep.next{fs1, m1} == Zv : S.MStep} -> Empty) ->
  {S.msteps(Nat.sub(N0, 2n), ts, fns, Yv) == Zv : S.MStep}:
  match N0:
    case 0n:
      Empty.absurd({S.msteps(0n, ts, fns, Yv) == Zv : S.MStep}, ne0(e))
    case 1n+N1:
      match N1:
        case 0n:
          Empty.absurd({S.msteps(0n, ts, fns, Yv) == Zv : S.MStep}, ne1(Equal.trans(S.MStep, S.MStep.next{fs1, m1},
            S.msteps(1n, ts, fns, S.MStep.next{fs0, m0}), Zv, Equal.sym(S.MStep, S.msteps(1n, ts, fns, S.MStep.next{fs0, m0}), S.MStep.next{fs1, m1}, h1), e)))
        case 1n+N2:
          +e1 = Equal.trans(S.MStep, S.msteps(1n+N2, ts, fns, S.MStep.next{fs1, m1}), S.msteps(1n+N2, ts, fns, S.msteps(1n, ts, fns, S.MStep.next{fs0, m0})), Zv,
            Equal.cong(S.MStep, S.MStep, x => S.msteps(1n+N2, ts, fns, x), S.MStep.next{fs1, m1}, S.msteps(1n, ts, fns, S.MStep.next{fs0, m0}),
              Equal.sym(S.MStep, S.msteps(1n, ts, fns, S.MStep.next{fs0, m0}), S.MStep.next{fs1, m1}, h1)),
            Equal.trans(S.MStep, S.msteps(1n+N2, ts, fns, S.msteps(1n, ts, fns, S.MStep.next{fs0, m0})), S.msteps(Nat.add(1n, 1n+N2), ts, fns, S.MStep.next{fs0, m0}), Zv,
              Equal.sym(S.MStep, S.msteps(Nat.add(1n, 1n+N2), ts, fns, S.MStep.next{fs0, m0}), S.msteps(1n+N2, ts, fns, S.msteps(1n, ts, fns, S.MStep.next{fs0, m0})),
                S.steps.add(1n, 1n+N2, ts, fns, S.MStep.next{fs0, m0})), e))
          %Equal.sym(Nat, Nat.sub(N2, 0n), N2, Q.sub0(N2)) : {S.msteps(_, ts, fns, Yv) == Zv : S.MStep}
          Equal.trans(S.MStep, S.msteps(N2, ts, fns, Yv), S.msteps(N2, ts, fns, S.msteps(1n, ts, fns, S.MStep.next{fs1, m1})), Zv,
            Equal.cong(S.MStep, S.MStep, x => S.msteps(N2, ts, fns, x), Yv, S.msteps(1n, ts, fns, S.MStep.next{fs1, m1}),
              Equal.sym(S.MStep, S.msteps(1n, ts, fns, S.MStep.next{fs1, m1}), Yv, h2)),
            Equal.trans(S.MStep, S.msteps(N2, ts, fns, S.msteps(1n, ts, fns, S.MStep.next{fs1, m1})), S.msteps(Nat.add(1n, N2), ts, fns, S.MStep.next{fs1, m1}), Zv,
              Equal.sym(S.MStep, S.msteps(Nat.add(1n, N2), ts, fns, S.MStep.next{fs1, m1}), S.msteps(N2, ts, fns, S.msteps(1n, ts, fns, S.MStep.next{fs1, m1})),
                S.steps.add(1n, N2, ts, fns, S.MStep.next{fs1, m1})), e1))

# frame never equals OomStep (either done for run, or pops top frame for helper!)
def oom.ne.callers(callers: List<&2, Wa.Wasm.Frame>, +oom: List<&2, U32>, +mm: Wa.Wasm.Memory,
  +fr: Wa.Wasm.Frame, +m0: Wa.Wasm.Memory, e: {S.MStep.next{Con{fr, callers}, m0} == S.mstep.of(Wa.Wasm.Step.done{oom, mm}, callers) : S.MStep}) -> Empty:
  match callers:
    case Nil{}:
      S.next.not_done(Con{fr, Nil{}}, m0, oom, mm, e)
    case Con{Wa.Wasm.Frame{c, l, r, s, lc}, rest}:
      callers.ne(Wa.Wasm.Frame{c, l, r, s, lc}, rest,
        Equal.cong(S.MStep, List<&2, Wa.Wasm.Frame>, z => mst.callers(z),
          S.MStep.next{Con{fr, Con{Wa.Wasm.Frame{c, l, r, s, lc}, rest}}, m0},
          S.MStep.next{Con{Wa.Wasm.Frame{c, l, r, List.append(&2, U32, List.reverse(&2, U32, oom), s), lc}, rest}, mm}, e))

def oom.ne.frame(in_func: Bool, +oom: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mm: Wa.Wasm.Memory,
  +fr: Wa.Wasm.Frame, +m0: Wa.Wasm.Memory, e: {S.MStep.next{Con{fr, callers}, m0} == OomStep(in_func, oom, callers, mm) : S.MStep}) -> Empty:
  match in_func:
    case False{}:
      S.next.not_done(Con{fr, callers}, m0, [1], mm, e)
    case True{}:
      oom.ne.callers(callers, oom, mm, fr, m0, e)

def loop.fuel2(+f: Nat, +k: Nat) -> N.Le(1n+f, Nat.add(Nat.add(2n, Nat.add(k, 2n)), Nat.sub(f, 2n))):
  match f:
    case 0n: Unit{}
    case 1n+f1:
      match f1:
        case 0n: N.le_zero(Nat.add(Nat.add(k, 2n), 0n))
        case 1n+f2:
          %Equal.sym(Nat, Nat.sub(f2, 0n), f2, Q.sub0(f2)) : N.Le(3n+f2, 2n+Nat.add(Nat.add(k, 2n), _))
          N.le_rw_r(1n+f2, Nat.add(Nat.add(k, 1n), 1n+f2), Nat.add(Nat.add(k, 2n), f2),
            Equal.trans(Nat, Nat.add(Nat.add(k, 1n), 1n+f2), 1n+Nat.add(Nat.add(k, 1n), f2), Nat.add(Nat.add(k, 2n), f2),
              N.add_succ_r(Nat.add(k, 1n), f2),
              Equal.cong(Nat, Nat, z => Nat.add(z, f2), 1n+Nat.add(k, 1n), Nat.add(k, 2n),
                Equal.sym(Nat, Nat.add(k, 2n), 1n+Nat.add(k, 1n), N.add_succ_r(k, 1n)))),
            N.le_add_l(Nat.add(k, 1n), 1n+f2))

# Helper call: Cir.code.pops vs Cir.regs.set_many
# -----------------------------------------------

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def pops.rg(+rg: List<&2, U32>, dsts: List<&2, Nat>, vals: List<&2, U32>) -> List<&2, U32>:
  match dsts vals:
    case Con{r, dr} Con{v, vr}:
      List.set(&2, U32, pops.rg(rg, dr, vr), r, v)
    case _ _:
      rg

def pops.loc(+base: U32, +loc: List<&2, U32>, dsts: List<&2, Nat>, vals: List<&2, U32>) -> List<&2, U32>:
  match dsts vals:
    case Con{r, dr} Con{v, vr}:
      List.set(&2, U32, pops.loc(base, loc, dr, vr), U32.to_nat(Cr.Cir.l.of(base, r)), v)
    case _ _:
      loc

def pops.len(dsts: List<&2, Nat>, vals: List<&2, U32>, +rg: List<&2, U32>) ->
  {List.length(&2, U32, pops.rg(rg, dsts, vals)) == List.length(&2, U32, rg) : Nat}:
  match dsts vals:
    case Nil{} _: {==}
    case Con{_, _} Nil{}: {==}
    case Con{+r, +dr} Con{+v, +vr}:
      Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, pops.rg(rg, dr, vr), r, v)),
        List.length(&2, U32, pops.rg(rg, dr, vr)), List.length(&2, U32, rg),
        set.len(pops.rg(rg, dr, vr), r, v), pops.len(dr, vr, rg))

def pops.set_many(dsts: List<&2, Nat>, vals: List<&2, U32>, +R: Nat, +rg: List<&2, U32>,
  +hrg: {List.length(&2, U32, rg) == R : Nat},
  +hok: {V.ok.regs(dsts, R) == True{} : Bool}, +hlen: {List.length(&2, Nat, dsts) == List.length(&2, U32, vals) : Nat}) ->
  {Cr.Cir.regs.set_many(rg, dsts, vals) == Some{pops.rg(rg, dsts, vals)} : Maybe<&2, List<&2, U32>>}:
  match dsts vals:
    case Nil{} Nil{}: {==}
    case Nil{} Con{+v, +vr}:
      Empty.absurd({None{} == Some{rg} : Maybe<&2, List<&2, U32>>}, N.le_rw_l(0n, 1n+List.length(&2, U32, vr), 0n, hlen, Unit{}))
    case Con{+r, +dr} Nil{}:
      Empty.absurd({None{} == Some{rg} : Maybe<&2, List<&2, U32>>}, N.le_rw_l(0n, 1n+List.length(&2, Nat, dr), 0n, Equal.sym(Nat, 1n+List.length(&2, Nat, dr), 0n, hlen), Unit{}))
    case Con{+r, +dr} Con{+v, +vr}:
      +hr = I.and.l(Nat.is_lt(r, R), V.ok.regs(dr, R), hok)
      +hdr = I.and.r(Nat.is_lt(r, R), V.ok.regs(dr, R), hok)
      +hlr = Equal.cong(Nat, Nat, z => pred(z), 1n+List.length(&2, Nat, dr), 1n+List.length(&2, U32, vr), hlen)
      +em1 = pops.set_many(dr, vr, R, rg, hrg, hdr, hlr)
      +rg1 = pops.rg(rg, dr, vr)
      +elen1 = Equal.trans(Nat, List.length(&2, U32, rg1), List.length(&2, U32, rg), R, pops.len(dr, vr, rg), hrg)
      +hlt = {(%Equal.sym(Nat, List.length(&2, U32, rg1), R, elen1) : {Nat.is_lt(r, _) == True{} : Bool}; hr) :
        {Nat.is_lt(r, List.length(&2, U32, rg1)) == True{} : Bool}}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.regs.set_many(rg, dr, vr), Some{rg1}, em1) :
        {Cr.Cir.regs.set_many.then(_, r, v) == Some{List.set(&2, U32, rg1, r, v)} : Maybe<&2, List<&2, U32>>}
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, rg1)), True{}, hlt) :
        {Cr.Cir.regs.set.if(_, rg1, r, v) == Some{List.set(&2, U32, rg1, r, v)} : Maybe<&2, List<&2, U32>>}
      {==}

def pops.hl(dsts: List<&2, Nat>, vals: List<&2, U32>, +in_func: Bool, +base: U32, +a: U32, +n: U32, +on: U32, +R: Nat, +MX: U32,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +hR: N.Le(8n+R, U32.to_nat(MX)),
  hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hok: {V.ok.regs(dsts, R) == True{} : Bool}, +hlen: {List.length(&2, Nat, dsts) == List.length(&2, U32, vals) : Nat}) ->
  StmtLoc(in_func, base, a, n, on, R, pops.rg(rg, dsts, vals), pops.loc(base, loc, dsts, vals)):
  match dsts vals:
    case Nil{} Nil{}: hl
    case Nil{} Con{_, +vr}:
      Empty.absurd(StmtLoc(in_func, base, a, n, on, R, rg, loc), N.le_rw_l(0n, 1n+List.length(&2, U32, vr), 0n, hlen, Unit{}))
    case Con{_, +dr} Nil{}:
      Empty.absurd(StmtLoc(in_func, base, a, n, on, R, rg, loc), N.le_rw_l(0n, 1n+List.length(&2, Nat, dr), 0n, Equal.sym(Nat, 1n+List.length(&2, Nat, dr), 0n, hlen), Unit{}))
    case Con{+r, +dr} Con{+v, +vr}:
      +hr = I.and.l(Nat.is_lt(r, R), V.ok.regs(dr, R), hok)
      +hdr = I.and.r(Nat.is_lt(r, R), V.ok.regs(dr, R), hok)
      +hlr = Equal.cong(Nat, Nat, z => pred(z), 1n+List.length(&2, Nat, dr), 1n+List.length(&2, U32, vr), hlen)
      loc.set.hl(in_func, base, r, v, a, n, on, R, MX, pops.rg(rg, dr, vr), pops.loc(base, loc, dr, vr), hr, hR,
        pops.hl(dr, vr, in_func, base, a, n, on, R, MX, rg, loc, hR, hl, hdr, hlr))

def pops.steps(dsts: List<&2, Nat>, vals: List<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +base: U32, +loc: List<&2, U32>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat,
  +stk: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  +hlen: {List.length(&2, Nat, dsts) == List.length(&2, U32, vals) : Nat}) ->
  {S.msteps(List.length(&2, Nat, dsts), ts, fns, Q.Cfg(Cr.Cir.code.pops(base, dsts, K), ls, res, List.append(&2, U32, List.reverse(&2, U32, vals), stk), loc, callers, M)) ==
    Q.Cfg(K, ls, res, stk, pops.loc(base, loc, dsts, vals), callers, M) : S.MStep}:
  match dsts vals:
    case Nil{} Nil{}: {==}
    case Nil{} Con{+v, +vr}:
      Empty.absurd({S.msteps(0n, ts, fns, Q.Cfg(K, ls, res, List.append(&2, U32, List.reverse(&2, U32, Con{v, vr}), stk), loc, callers, M)) == Q.Cfg(K, ls, res, stk, loc, callers, M) : S.MStep},
        N.le_rw_l(0n, 1n+List.length(&2, U32, vr), 0n, hlen, Unit{}))
    case Con{+r, +dr} Nil{}:
      Empty.absurd({S.msteps(1n+List.length(&2, Nat, dr), ts, fns, Q.Cfg(Cr.Cir.code.pops(base, Con{r, dr}, K), ls, res, stk, loc, callers, M)) == Q.Cfg(K, ls, res, stk, loc, callers, M) : S.MStep},
        N.le_rw_l(0n, 1n+List.length(&2, Nat, dr), 0n, Equal.sym(Nat, 1n+List.length(&2, Nat, dr), 0n, hlen), Unit{}))
    case Con{+r, +dr} Con{+v, +vr}:
      +hlr = Equal.cong(Nat, Nat, z => pred(z), 1n+List.length(&2, Nat, dr), 1n+List.length(&2, U32, vr), hlen)
      +Ks = {Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), K} : List<&2, Wa.Wasm.Instr>}
      +loc1 = pops.loc(base, loc, dr, vr)
      +loc2 = List.set(&2, U32, loc1, U32.to_nat(Cr.Cir.l.of(base, r)), v)
      +es1 = pops.steps(dr, vr, ts, fns, base, loc, Ks, ls, res, Con{v, stk}, callers, M, hlr)
      +estk = Equal.trans(List<&2, U32>, List.append(&2, U32, List.reverse(&2, U32, Con{v, vr}), stk),
        List.append(&2, U32, List.append(&2, U32, List.reverse(&2, U32, vr), [v]), stk),
        List.append(&2, U32, List.reverse(&2, U32, vr), Con{v, stk}),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, stk),
          List.reverse(&2, U32, Con{v, vr}), List.append(&2, U32, List.reverse(&2, U32, vr), [v]), A.revgo.app.u32(vr, Nil{}, [v])),
        A.app.assoc(List.reverse(&2, U32, vr), [v], stk))
      +eq0 = S.steps.then(List.length(&2, Nat, dr), 1n, ts, fns,
        Q.Cfg(Cr.Cir.code.pops(base, dr, Ks), ls, res, List.append(&2, U32, List.reverse(&2, U32, vr), Con{v, stk}), loc, callers, M),
        Q.Cfg(Ks, ls, res, Con{v, stk}, loc1, callers, M), Q.Cfg(K, ls, res, stk, loc2, callers, M), es1, {==})
      %I.add.one(List.length(&2, Nat, dr)) :
        {S.msteps(_, ts, fns, Q.Cfg(Cr.Cir.code.pops(base, Con{r, dr}, K), ls, res, List.append(&2, U32, List.reverse(&2, U32, Con{v, vr}), stk), loc, callers, M)) == Q.Cfg(K, ls, res, stk, loc2, callers, M) : S.MStep}
      %Equal.sym(List<&2, U32>, List.append(&2, U32, List.reverse(&2, U32, Con{v, vr}), stk), List.append(&2, U32, List.reverse(&2, U32, vr), Con{v, stk}), estk) :
        {S.msteps(Nat.add(List.length(&2, Nat, dr), 1n), ts, fns, Q.Cfg(Cr.Cir.code.pops(base, dr, Ks), ls, res, _, loc, callers, M)) == Q.Cfg(K, ls, res, stk, loc2, callers, M) : S.MStep}
      eq0

# Conditionals: if{c, t, e}
# -------------------------

def if.z(z: Bool, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat,
  +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +vc: U32,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okc: {E.ok.expr(c, R) == True{} : Bool},
  +evc: {Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{vc} : Maybe<&2, U32>},
  +ez: {U32.is_zero(vc) == z : Bool},
  +ot: Cr.Cir.Out, +oe: Cr.Cir.Out,
  pt: GPost(ot, fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}]),
    Con{Wa.Wasm.Label{0n, None{}, Cr.Cir.code.stmt(base, oom, e, 1n+d, []), 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}},
    [Wa.Wasm.Instr.br{1}],
    Con{Wa.Wasm.Label{0n, None{}, Cr.Cir.code.stmt(base, oom, e, 1n+d, []), 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}},
    a, n, loc, callers, pg, lm, gs, m, P, G),
  pe: GPost(oe, fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, e, 1n+d, []),
    Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    [],
    Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    a, n, loc, callers, pg, lm, gs, m, P, G)) ->
  GPost(Cr.Cir.exec.no_br(Cr.Cir.exec.if.of(z, u => ot, u => oe)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.if{c, t, e}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match z:
    case False{}:
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +Xt = Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])
      +Xe = Cr.Cir.code.stmt(base, oom, e, 1n+d, [])
      +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +LS2 = {Con{Wa.Wasm.Label{0n, None{}, Xe, 0n}, LS1} : List<&2, Wa.Wasm.Label>}
      +X0 = Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.if{c, t, e}, d, K)
      +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, Xt}} : List<&2, Wa.Wasm.Instr>}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
      +C2 = Q.Cfg(Cr.Cir.code.expr(base, c, Kc), LS2, res, [], loc, callers, M0)
      +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
      +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
        ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
      +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
      +eb = brif.go(ts, fns, vc, ez, 0, Xt, LS2, res, loc, callers, M0)
      +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Q.Cfg(Xt, LS2, res, [], loc, callers, M0), {==},
        S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Q.Cfg(Xt, LS2, res, [], loc, callers, M0), ec, eb))
      gpost.nobr.wrap(ot, fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G,
        Xt, LS2, [Wa.Wasm.Instr.br{1}], LS2, loc, pg, lm, m, N0, e0, fu, N.le_add_l(N0, fu),
        1n, loc2 => pg2 => lm2 => gs2 => m2 => {==}, pt)
    case True{}:
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +Xt = Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])
      +Xe = Cr.Cir.code.stmt(base, oom, e, 1n+d, [])
      +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +LS2 = {Con{Wa.Wasm.Label{0n, None{}, Xe, 0n}, LS1} : List<&2, Wa.Wasm.Label>}
      +X0 = Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.if{c, t, e}, d, K)
      +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, Xt}} : List<&2, Wa.Wasm.Instr>}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
      +C2 = Q.Cfg(Cr.Cir.code.expr(base, c, Kc), LS2, res, [], loc, callers, M0)
      +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
      +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
        ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
      +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
      +eb = brif.br0(ts, fns, vc, ez, Xt, Xe, LS1, res, loc, callers, M0)
      +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Q.Cfg(Xe, LS1, res, [], loc, callers, M0), {==},
        S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Q.Cfg(Xe, LS1, res, [], loc, callers, M0), ec, eb))
      gpost.nobr.wrap(oe, fu, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G,
        Xe, LS1, [], LS1, loc, pg, lm, m, N0, e0, fu, N.le_add_l(N0, fu),
        1n, loc2 => pg2 => lm2 => gs2 => m2 => {==}, pe)

def if.of(+fu: Nat, mc: Maybe<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat,
  +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okc: {E.ok.expr(c, R) == True{} : Bool},
  +evc: {Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mc : Maybe<&2, U32>},
  +ot: Cr.Cir.Out, +oe: Cr.Cir.Out,
  pt: GPost(ot, fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}]),
    Con{Wa.Wasm.Label{0n, None{}, Cr.Cir.code.stmt(base, oom, e, 1n+d, []), 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}},
    [Wa.Wasm.Instr.br{1}],
    Con{Wa.Wasm.Label{0n, None{}, Cr.Cir.code.stmt(base, oom, e, 1n+d, []), 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}},
    a, n, loc, callers, pg, lm, gs, m, P, G),
  pe: GPost(oe, fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, e, 1n+d, []),
    Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    [],
    Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls},
    a, n, loc, callers, pg, lm, gs, m, P, G)) ->
  GPost(Cr.Cir.exec.no_br(Cr.Cir.exec.if(mc, u => ot, u => oe)),
    fu, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.if{c, t, e}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match mc:
    case None{}: Inl{(0n, Unit{})}
    case Some{+vc}:
      if.z(U32.is_zero(vc), fu, ts, fns, in_func, can_oom, base, oom, res, c, t, e, vc,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        okc, evc, {==}, ot, oe, pt, pe)

# Loops: while{c, body}
# ---------------------

def out.is_br(o: Cr.Cir.Out) -> Bool:
  match o:
    case Cr.Cir.Out.br{_, _}: True{}
    case _: False{}

def while.no_br.then(ob: Cr.Cir.Out, more: Cr.Cir.State -> Cr.Cir.Out,
  hm: @st: Cr.Cir.State -> @k: Nat -> @st2: Cr.Cir.State -> {more(st) == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out} -> Empty,
  +k: Nat, +st2: Cr.Cir.State, e: {Cr.Cir.exec.then(Cr.Cir.exec.no_br(ob), more) == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out}) -> Empty:
  match ob:
    case Cr.Cir.Out.next{t}: hm(t, k, st2, e)
    case Cr.Cir.Out.br{_, _}: ft(Equal.cong(Cr.Cir.Out, Bool, z => out.is_br(z), Cr.Cir.Out.trap{}, Cr.Cir.Out.br{k, st2}, e))
    case Cr.Cir.Out.halt{s0, t}: ft(Equal.cong(Cr.Cir.Out, Bool, z => out.is_br(z), Cr.Cir.Out.halt{s0, t}, Cr.Cir.Out.br{k, st2}, e))
    case Cr.Cir.Out.out_of_memory{}: ft(Equal.cong(Cr.Cir.Out, Bool, z => out.is_br(z), Cr.Cir.Out.out_of_memory{}, Cr.Cir.Out.br{k, st2}, e))
    case Cr.Cir.Out.trap{}: ft(Equal.cong(Cr.Cir.Out, Bool, z => out.is_br(z), Cr.Cir.Out.trap{}, Cr.Cir.Out.br{k, st2}, e))
    case Cr.Cir.Out.not_done{}: ft(Equal.cong(Cr.Cir.Out, Bool, z => out.is_br(z), Cr.Cir.Out.not_done{}, Cr.Cir.Out.br{k, st2}, e))

def while.no_br.ifz(z: Bool, yes: Unit -> Cr.Cir.Out, +st: Cr.Cir.State,
  hy: @k: Nat -> @st2: Cr.Cir.State -> {yes(Unit{}) == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out} -> Empty,
  +k: Nat, +st2: Cr.Cir.State, e: {Cr.Cir.exec.if.of(z, yes, u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out}) -> Empty:
  match z:
    case False{}: hy(k, st2, e)
    case True{}: ft(Equal.cong(Cr.Cir.Out, Bool, x => out.is_br(x), Cr.Cir.Out.next{st}, Cr.Cir.Out.br{k, st2}, e))

def while.no_br.if(mc: Maybe<&2, U32>, yes: Unit -> Cr.Cir.Out, +st: Cr.Cir.State,
  hy: @k: Nat -> @st2: Cr.Cir.State -> {yes(Unit{}) == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out} -> Empty,
  +k: Nat, +st2: Cr.Cir.State, e: {Cr.Cir.exec.if(mc, yes, u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out}) -> Empty:
  match mc:
    case None{}: ft(Equal.cong(Cr.Cir.Out, Bool, x => out.is_br(x), Cr.Cir.Out.trap{}, Cr.Cir.Out.br{k, st2}, e))
    case Some{x}: while.no_br.ifz(U32.is_zero(x), yes, st, hy, k, st2, e)

def while.no_br(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +k: Nat, +st2: Cr.Cir.State,
  e: {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, st) == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out}) -> Empty:
  match f:
    case 0n:
      ft(Equal.cong(Cr.Cir.Out, Bool, x => out.is_br(x), Cr.Cir.Out.not_done{}, Cr.Cir.Out.br{k, st2}, e))
    case 1n+(+f1):
      while.no_br.if(Cr.Cir.eval.in(in_func, c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f1, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f1, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
        st, k1 => st3 => e1 => while.no_br.then(Cr.Cir.exec.go(f1, funcs, in_func, body, st),
          t => Cr.Cir.exec.go(f1, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t),
          t => k2 => st4 => e2 => while.no_br(f1, funcs, in_func, c, body, t, k2, st4, e2), k1, st3, e1),
        k, st2, e)

def next.skip2(f: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +C0: S.MStep, +fs2: List<&2, Wa.Wasm.Frame>, +m2: Wa.Wasm.Memory,
  e02: {S.msteps(2n, ts, fns, C0) == S.MStep.next{fs2, m2} : S.MStep},
  p: S.is.next(S.msteps(f, ts, fns, C0))) -> S.is.next(S.msteps(Nat.sub(f, 2n), ts, fns, S.MStep.next{fs2, m2})):
  match f:
    case 0n: Unit{}
    case 1n+f1:
      match f1:
        case 0n: Unit{}
        case 1n+(+f2):
          %Equal.sym(Nat, Nat.sub(f2, 0n), f2, Q.sub0(f2)) : S.is.next(S.msteps(_, ts, fns, S.MStep.next{fs2, m2}))
          %e02 : S.is.next(S.msteps(f2, ts, fns, _))
          %S.steps.add(2n, f2, ts, fns, C0) : S.is.next(_)
          p

def eq.no_br(o: Cr.Cir.Out, no_br: @k: Nat -> @st2: Cr.Cir.State -> {o == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out} -> Empty) ->
  {Cr.Cir.exec.no_br(o) == o : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{_}: {==}
    case Cr.Cir.Out.br{+k, +st2}: Empty.absurd({Cr.Cir.Out.trap{} == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out}, no_br(k, st2, {==}))
    case Cr.Cir.Out.halt{_, _}: {==}
    case Cr.Cir.Out.out_of_memory{}: {==}
    case Cr.Cir.Out.trap{}: {==}
    case Cr.Cir.Out.not_done{}: {==}

def post.skip.to(o: Cr.Cir.Out, +f: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +B: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs2: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  no_br: @k: Nat -> @st2: Cr.Cir.State -> {o == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out} -> Empty,
  p: SPost.to(o, f, ts, fns, in_func, base, oom, res, R, Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K}, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs2, m, P, G)) ->
  SPost.to(o, Nat.sub(f, 2n), ts, fns, in_func, base, oom, res, R, B,
    Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}}, K, ls, a, n, loc, callers, pg, lm, gs, gs2, m, P, G):
  match o:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          (+N2, (+loc2, (+m2, (eq, (hl2, hI2))))) = p
          +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
          +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
          +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, LS1} : List<&2, Wa.Wasm.Label>}
          +F0 = {Wa.Wasm.Frame{X0, ls, res, [], loc} : Wa.Wasm.Frame}
          +F1 = {Wa.Wasm.Frame{[Cr.Cir.i.loop(B)], LS1, res, [], loc} : Wa.Wasm.Frame}
          +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
          +Zv = Q.Cfg(K, ls, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs2, m2})
          (Nat.sub(N2, 2n), (loc2, (m2, (skip2(N2, ts, fns, Con{F0, callers}, M0, Con{F1, callers}, M0, C2, Zv, eq, {==}, {==},
            e0 => code.ne(Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K, Equal.cong(S.MStep, List<&2, Wa.Wasm.Instr>, z => mst.code(z), S.MStep.next{Con{F0, callers}, M0}, Zv, e0)),
            e1 => labels.ne(Wa.Wasm.Label{0n, None{}, K, 0n}, ls, Equal.cong(S.MStep, List<&2, Wa.Wasm.Label>, z => mst.labels(z), S.MStep.next{Con{F1, callers}, M0}, Zv, e1))), (hl2, hI2)))))
    case Cr.Cir.Out.br{+k, +st2}:
      +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
      Empty.absurd(SPost.to(Cr.Cir.Out.br{k, st2}, Nat.sub(f, 2n), ts, fns, in_func, base, oom, res, R, B, LS2, K, ls, a, n, loc, callers, pg, lm, gs, gs2, m, P, G),
        no_br(k, st2, {==}))
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          (+N2, (+mm, (eq, ok))) = p
          +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
          +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
          +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
          +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, LS1} : List<&2, Wa.Wasm.Label>}
          +F0 = {Wa.Wasm.Frame{X0, ls, res, [], loc} : Wa.Wasm.Frame}
          +F1 = {Wa.Wasm.Frame{[Cr.Cir.i.loop(B)], LS1, res, [], loc} : Wa.Wasm.Frame}
          +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
          (Nat.sub(N2, 2n), (mm, (skip2(N2, ts, fns, Con{F0, callers}, M0, Con{F1, callers}, M0, C2, S.MStep.done{[s0], mm}, eq, {==}, {==},
            e0 => S.next.not_done(Con{F0, callers}, M0, [s0], mm, e0),
            e1 => S.next.not_done(Con{F1, callers}, M0, [s0], mm, e1)), ok)))
    case Cr.Cir.Out.out_of_memory{}:
      (+N2, (+mm, eq)) = p
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
      +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, LS1} : List<&2, Wa.Wasm.Label>}
      +F0 = {Wa.Wasm.Frame{X0, ls, res, [], loc} : Wa.Wasm.Frame}
      +F1 = {Wa.Wasm.Frame{[Cr.Cir.i.loop(B)], LS1, res, [], loc} : Wa.Wasm.Frame}
      +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
      (Nat.sub(N2, 2n), (mm, skip2(N2, ts, fns, Con{F0, callers}, M0, Con{F1, callers}, M0, C2, OomStep(in_func, oom, callers, mm), eq, {==}, {==},
        e0 => oom.ne.frame(in_func, oom, callers, mm, F0, M0, e0),
        e1 => oom.ne.frame(in_func, oom, callers, mm, F1, M0, e1))))
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}:
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
      +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, LS1} : List<&2, Wa.Wasm.Label>}
      +F0 = {Wa.Wasm.Frame{X0, ls, res, [], loc} : Wa.Wasm.Frame}
      next.skip2(f, ts, fns, S.MStep.next{Con{F0, callers}, M0}, Con{Wa.Wasm.Frame{B, LS2, res, [], loc}, callers}, M0, {==}, p)

def gpost.skip(o: Cr.Cir.Out, +f: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +B: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  no_br: @k: Nat -> @st2: Cr.Cir.State -> {o == Cr.Cir.Out.br{k, st2} : Cr.Cir.Out} -> Empty,
  p: GPost(o, f, ts, fns, in_func, can_oom, base, oom, res, R, Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K}, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G)) ->
  GPost(o, Nat.sub(f, 2n), ts, fns, in_func, can_oom, base, oom, res, R, B,
    Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}}, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match p:
    case Inl{(+k, r)}:
      Inl{(k, post.skip.to(o, f, ts, fns, in_func, base, oom, res, R, B, K, ls, a, n, loc, callers, pg, lm, gs, S.Drop(k, gs), m, P, G, no_br, r))}
    case Inr{(hco, (+N2, (+mm, (+k, (hg, eq)))))}:
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
      +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, LS1} : List<&2, Wa.Wasm.Label>}
      +F0 = {Wa.Wasm.Frame{X0, ls, res, [], loc} : Wa.Wasm.Frame}
      +F1 = {Wa.Wasm.Frame{[Cr.Cir.i.loop(B)], LS1, res, [], loc} : Wa.Wasm.Frame}
      +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
      Inr{(hco, (Nat.sub(N2, 2n), (mm, (k, (hg, skip2(N2, ts, fns, Con{F0, callers}, M0, Con{F1, callers}, M0, C2, OomStep(in_func, oom, callers, mm), eq, {==}, {==},
        e0 => oom.ne.frame(in_func, oom, callers, mm, F0, M0, e0),
        e1 => oom.ne.frame(in_func, oom, callers, mm, F1, M0, e1)))))))}

def while.next.compose(+ow: Cr.Cir.Out, +f: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +R: Nat,
  +B: List<&2, Wa.Wasm.Instr>, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +loc2: List<&2, U32>, +pg2: U32, +lm2: U32, +m2: Wa.Wasm.Bytes, +k1: Nat, +Npre: Nat,
  +epre: {S.msteps(Npre, ts, fns, Q.Cfg(Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K}, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(B, Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}}, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, S.Drop(k1, gs), m2}) : S.MStep},
  +hf: N.Le(1n+f, Nat.add(Npre, Nat.sub(f, 2n))),
  no_br: @kw: Nat -> @stw: Cr.Cir.State -> {ow == Cr.Cir.Out.br{kw, stw} : Cr.Cir.Out} -> Empty,
  gw: GPost(ow, Nat.sub(f, 2n), ts, fns, in_func, can_oom, base, oom, res, R, B,
    Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}}, K, ls,
    a, n, loc2, callers, pg2, lm2, S.Drop(k1, gs), m2, P, G)) ->
  GPost(ow, 1n+f, ts, fns, in_func, can_oom, base, oom, res, R, Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K}, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match gw:
    case Inl{(+k2, rw)}:
      +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
      +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
      +gs1 = S.Drop(k1, gs)
      Inl{(Nat.add(k1, k2), (%Equal.sym(List<&2, Bool>, S.Drop(Nat.add(k1, k2), gs), S.Drop(k2, gs1), S.drop.add(k1, gs, k2)) :
        SPost.to(ow, 1n+f, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, _, m, P, G);
        %eq.no_br(ow, no_br) :
        SPost.to(_, 1n+f, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, S.Drop(k2, gs1), m, P, G);
        post.nobr.wrap.to(ow, 1n+f, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, S.Drop(k2, gs1), m, P, G,
          B, LS2, K, ls, loc2, pg2, lm2, m2, Npre, epre, Nat.sub(f, 2n), hf, 0n, loc3 => pg3 => lm3 => m3 => {==}, rw)))}
    case Inr{(hco, (+N3, (+mm, (+k2, (hg, eq2)))))}:
      +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
      +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
      +gs1 = S.Drop(k1, gs)
      Inr{(hco, (Nat.add(Npre, N3), (mm, (Nat.add(k1, k2), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k1, k2)),
        List.get(&2, Bool, gs1, k2), Some{False{}}, S.get.add(k1, gs, k2), hg),
        S.steps.then(Npre, N3, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
          Q.Cfg(B, LS2, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs1, m2}), OomStep(in_func, oom, callers, mm), epre, eq2))))))}

def while.z(z: Bool, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat,
  +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +vc: U32,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okc: {E.ok.expr(c, R) == True{} : Bool},
  +evc: {Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{vc} : Maybe<&2, U32>},
  +ez: {U32.is_zero(vc) == z : Bool},
  ob: Cr.Cir.Out,
  pb: GPost(ob, f, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}]),
    Con{Wa.Wasm.Label{0n, Some{Cr.Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])}})}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}},
    [Wa.Wasm.Instr.br{0}],
    Con{Wa.Wasm.Label{0n, Some{Cr.Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])}})}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}},
    a, n, loc, callers, pg, lm, gs, m, P, G),
  pw: @rg2: List<&2, U32> -> @cl2: Cr.Cir.Cells -> @fr2: U32 -> @nx2: U32 -> @fi2: U32 -> @im2: U32 -> @pg2: U32 -> @lm2: U32 ->
    @inp2: List<&2, Word(8n)> -> @ou2: List<&2, Word(8n)> -> @on2: U32 -> @loc2: List<&2, U32> -> @m2: Wa.Wasm.Bytes -> @gs1: List<&2, Bool> ->
    StmtLoc(in_func, base, a, n, on2, R, rg2, loc2) ->
    Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2) ->
    GPost(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
      f, ts, fns, in_func, can_oom, base, oom, res, R,
      Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.while{c, body}, d, K), ls, K, ls, a, n, loc2, callers, pg2, lm2, gs1, m2, P, G)) ->
  GPost(Cr.Cir.exec.if.of(z,
      u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(ob), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
      u => Cr.Cir.Out.next{Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)}),
    1n+f, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.while{c, body}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match z:
    case True{}:
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
      +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
      +B = Cr.Cir.code.expr(base, c, Kc)
      +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
      +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, LS1} : List<&2, Wa.Wasm.Label>}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
      +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
      +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
      +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
        ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
      +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
      +eb = brif.br1(ts, fns, vc, ez, Xb, Wa.Wasm.Label{0n, Some{B}, [], 0n}, K, ls, res, loc, callers, M0)
      +eq = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Q.Cfg(K, ls, res, [], loc, callers, M0), {==},
        S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Q.Cfg(K, ls, res, [], loc, callers, M0), ec, eb))
      Inl{(0n, (N0, (loc, (m, (eq, (hl, hI))))))}
    case False{}:
      match ob:
        case Cr.Cir.Out.br{_, _}: Inl{(0n, Unit{})}
        case Cr.Cir.Out.trap{}: Inl{(0n, Unit{})}
        case Cr.Cir.Out.halt{+s0, st2}:
          match st2:
            case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
              match pb:
                case Inr{(hco, (+N2, (+mm, (+k, (hg, eq)))))}:
                  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
                  +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
                  +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
                  +B = Cr.Cir.code.expr(base, c, Kc)
                  +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
                  +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
                  +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
                  +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
                  +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
                  +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
                    ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
                  +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
                  +eb = brif.go(ts, fns, vc, ez, 1, Xb, LS2, res, loc, callers, M0)
                  +Cb = Q.Cfg(Xb, LS2, res, [], loc, callers, M0)
                  +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Cb, {==}, S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Cb, ec, eb))
                  Inr{(hco, (Nat.add(N0, N2), (mm, (k, (hg, S.steps.then(N0, N2, ts, fns, C0, Cb, OomStep(in_func, oom, callers, mm), e0, eq))))))}
                case Inl{(+k1, (+N2, (+mm, (eq, ok))))}:
                  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
                  +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
                  +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
                  +B = Cr.Cir.code.expr(base, c, Kc)
                  +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
                  +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
                  +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
                  +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
                  +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
                  +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
                    ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
                  +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
                  +eb = brif.go(ts, fns, vc, ez, 1, Xb, LS2, res, loc, callers, M0)
                  +Cb = Q.Cfg(Xb, LS2, res, [], loc, callers, M0)
                  +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Cb, {==}, S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Cb, ec, eb))
                  Inl{(k1, (Nat.add(N0, N2), (mm, (S.steps.then(N0, N2, ts, fns, C0, Cb, S.MStep.done{[s0], mm}, e0, eq), ok))))}
        case Cr.Cir.Out.out_of_memory{}:
          match pb:
            case Inr{(hco, (+N2, (+mm, (+k, (hg, eq)))))}:
              +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
              +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
              +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
              +B = Cr.Cir.code.expr(base, c, Kc)
              +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
              +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
              +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
              +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
              +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
              +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
                ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
              +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
              +eb = brif.go(ts, fns, vc, ez, 1, Xb, LS2, res, loc, callers, M0)
              +Cb = Q.Cfg(Xb, LS2, res, [], loc, callers, M0)
              +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Cb, {==}, S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Cb, ec, eb))
              Inr{(hco, (Nat.add(N0, N2), (mm, (k, (hg, S.steps.then(N0, N2, ts, fns, C0, Cb, OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, (+N2, (+mm, eq)))}:
              +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
              +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
              +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
              +B = Cr.Cir.code.expr(base, c, Kc)
              +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
              +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
              +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
              +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
              +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
              +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
                ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
              +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
              +eb = brif.go(ts, fns, vc, ez, 1, Xb, LS2, res, loc, callers, M0)
              +Cb = Q.Cfg(Xb, LS2, res, [], loc, callers, M0)
              +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Cb, {==}, S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Cb, ec, eb))
              Inl{(k1, (Nat.add(N0, N2), (mm, S.steps.then(N0, N2, ts, fns, C0, Cb, OomStep(in_func, oom, callers, mm), e0, eq))))}
        case Cr.Cir.Out.not_done{}:
          match pb:
            case Inr{(hco, (+N2, (+mm, (+k, (hg, eq)))))}:
              +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
              +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
              +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
              +B = Cr.Cir.code.expr(base, c, Kc)
              +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
              +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
              +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
              +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
              +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
              +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
                ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
              +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
              +eb = brif.go(ts, fns, vc, ez, 1, Xb, LS2, res, loc, callers, M0)
              +Cb = Q.Cfg(Xb, LS2, res, [], loc, callers, M0)
              +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Cb, {==}, S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Cb, ec, eb))
              Inr{(hco, (Nat.add(N0, N2), (mm, (k, (hg, S.steps.then(N0, N2, ts, fns, C0, Cb, OomStep(in_func, oom, callers, mm), e0, eq))))))}
            case Inl{(+k1, rb)}:
              +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
              +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
              +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
              +B = Cr.Cir.code.expr(base, c, Kc)
              +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
              +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
              +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
              +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
              +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
              +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
                ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
              +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
              +eb = brif.go(ts, fns, vc, ez, 1, Xb, LS2, res, loc, callers, M0)
              +Cb = Q.Cfg(Xb, LS2, res, [], loc, callers, M0)
              +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Cb, {==}, S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Cb, ec, eb))
              +hf0 = N.le_trans(1n+f, 2n+Nat.add(Nat.add(E.cost(c), 2n), f), Nat.add(N0, f),
                N.le_add_l(1n+Nat.add(E.cost(c), 2n), f),
                N.le_rw_r(2n+Nat.add(Nat.add(E.cost(c), 2n), f), 2n+Nat.add(Nat.add(E.cost(c), 2n), f), Nat.add(N0, f),
                  Equal.sym(Nat, Nat.add(Nat.add(2n, Nat.add(E.cost(c), 2n)), f), Nat.add(2n, Nat.add(Nat.add(E.cost(c), 2n), f)), Z.add.assoc(2n, Nat.add(E.cost(c), 2n), f)),
                  N.le_refl(2n+Nat.add(Nat.add(E.cost(c), 2n), f))))
              Inl{(k1, S.next.wrap(1n+f, f, N0, ts, fns, C0, Cb, hf0, e0, rb))}
        case Cr.Cir.Out.next{st2}:
          match st2:
            case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
              match pb:
                case Inr{(hco, (+N2, (+mm, (+k, (hg, eq)))))}:
                  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
                  +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
                  +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
                  +B = Cr.Cir.code.expr(base, c, Kc)
                  +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
                  +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
                  +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
                  +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
                  +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
                  +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
                    ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
                  +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
                  +eb = brif.go(ts, fns, vc, ez, 1, Xb, LS2, res, loc, callers, M0)
                  +Cb = Q.Cfg(Xb, LS2, res, [], loc, callers, M0)
                  +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Cb, {==}, S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Cb, ec, eb))
                  Inr{(hco, (Nat.add(N0, N2), (mm, (k, (hg, S.steps.then(N0, N2, ts, fns, C0, Cb, OomStep(in_func, oom, callers, mm), e0, eq))))))}
                case Inl{(+k1, (+Nb, (+loc2, (+m2, (+eqb, (hl2, hI2))))))}:
                  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
                  +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
                  +Kc = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}} : List<&2, Wa.Wasm.Instr>}
                  +B = Cr.Cir.code.expr(base, c, Kc)
                  +X0 = {Con{Cr.Cir.i.block([Cr.Cir.i.loop(B)]), K} : List<&2, Wa.Wasm.Instr>}
                  +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
                  +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
                  +C2 = Q.Cfg(B, LS2, res, [], loc, callers, M0)
                  +C3 = Q.Cfg(Kc, LS2, res, [vc], loc, callers, M0)
                  +ec = E.sim.expr(c, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vc, evc, R, MX, okc, hR,
                    ts, fns, Kc, LS2, res, [], P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
                  +N0 = Nat.add(2n, Nat.add(E.cost(c), 2n))
                  +eb = brif.go(ts, fns, vc, ez, 1, Xb, LS2, res, loc, callers, M0)
                  +Cb = Q.Cfg(Xb, LS2, res, [], loc, callers, M0)
                  +e0 = S.steps.then(2n, Nat.add(E.cost(c), 2n), ts, fns, C0, C2, Cb, {==}, S.steps.then(E.cost(c), 2n, ts, fns, C2, C3, Cb, ec, eb))
                  +st2s = Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)
                  +ow = Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, st2s)
                  +gs1 = S.Drop(k1, gs)
                  +M2 = {Wa.Wasm.Memory{pg2, lm2, gs1, m2} : Wa.Wasm.Memory}
                  +Cend = Q.Cfg([Wa.Wasm.Instr.br{0}], LS2, res, [], loc2, callers, M2)
                  +Cloop = Q.Cfg(B, LS2, res, [], loc2, callers, M2)
                  +Npre = Nat.add(N0, Nat.add(Nb, 1n))
                  +epre = S.steps.then(N0, Nat.add(Nb, 1n), ts, fns, C0, Cb, Cloop, e0, S.steps.then(Nb, 1n, ts, fns, Cb, Cend, Cloop, eqb, {==}))
                  +gw = gpost.skip(ow, f, ts, fns, in_func, can_oom, base, oom, res, R, B, K, ls, a, n, loc2, callers, pg2, lm2, gs1, m2, P, G,
                    kw => stw => ew => while.no_br(f, funcs, in_func, c, body, st2s, kw, stw, ew),
                    pw(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, loc2, m2, gs1, hl2, hI2))
                  +hf = N.le_trans(1n+f, Nat.add(N0, Nat.sub(f, 2n)), Nat.add(Npre, Nat.sub(f, 2n)),
                    loop.fuel2(f, E.cost(c)), N.add_mono(N0, Npre, Nat.sub(f, 2n), Nat.sub(f, 2n), N.le_add_r(N0, Nat.add(Nb, 1n)), N.le_refl(Nat.sub(f, 2n))))
                  while.next.compose(ow, f, ts, fns, in_func, can_oom, base, oom, res, R, B, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G,
                    loc2, pg2, lm2, m2, k1, Npre, epre, hf, kw => stw => ew => while.no_br(f, funcs, in_func, c, body, st2s, kw, stw, ew), gw)

def while.of(+f: Nat, mc: Maybe<&2, U32>, +funcs: List<&2, Cr.Cir.Func>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat,
  +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +R: Nat, +MX: U32, +hR: N.Le(8n+R, U32.to_nat(MX)),
  +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>, +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +okc: {E.ok.expr(c, R) == True{} : Bool},
  +evc: {Cr.Cir.eval.in(in_func, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mc : Maybe<&2, U32>},
  ob: Cr.Cir.Out,
  pb: GPost(ob, f, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}]),
    Con{Wa.Wasm.Label{0n, Some{Cr.Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])}})}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}},
    [Wa.Wasm.Instr.br{0}],
    Con{Wa.Wasm.Label{0n, Some{Cr.Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])}})}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}},
    a, n, loc, callers, pg, lm, gs, m, P, G),
  pw: @rg2: List<&2, U32> -> @cl2: Cr.Cir.Cells -> @fr2: U32 -> @nx2: U32 -> @fi2: U32 -> @im2: U32 -> @pg2: U32 -> @lm2: U32 ->
    @inp2: List<&2, Word(8n)> -> @ou2: List<&2, Word(8n)> -> @on2: U32 -> @loc2: List<&2, U32> -> @m2: Wa.Wasm.Bytes -> @gs1: List<&2, Bool> ->
    StmtLoc(in_func, base, a, n, on2, R, rg2, loc2) ->
    Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2) ->
    GPost(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
      f, ts, fns, in_func, can_oom, base, oom, res, R,
      Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.while{c, body}, d, K), ls, K, ls, a, n, loc2, callers, pg2, lm2, gs1, m2, P, G)) ->
  GPost(Cr.Cir.exec.if(mc,
      u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(ob), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
      u => Cr.Cir.Out.next{Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)}),
    1n+f, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.while{c, body}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match mc:
    case None{}: Inl{(0n, Unit{})}
    case Some{+vc}:
      while.z(U32.is_zero(vc), f, funcs, ts, fns, in_func, can_oom, base, oom, res, c, body, vc,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        okc, evc, {==}, ob, pb, pw)

# Helper calls: call{fn, args, dsts, oom_zero}
# --------------------------------------------

def len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, t, ys)), Nat.add(List.length(&2, A, t), List.length(&2, A, ys)), len.app(A, t, ys))

def len.rep(-A: Data, n: Nat, +x: A) -> {List.length(&2, A, List.replicate(A, n, x)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.replicate(A, p, x)), p, len.rep(A, p, x))

def eval.many.len(es: List<&2, Cr.Cir.Expr>, +in_func: Bool, +st: Cr.Cir.State, +vs: List<&2, U32>,
  +ev: {Cr.Cir.eval.many(in_func, es, st) == Some{vs} : Maybe<&2, List<&2, U32>>}) ->
  {List.length(&2, U32, vs) == List.length(&2, Cr.Cir.Expr, es) : Nat}:
  match es:
    case Nil{}:
      +e0 = E.someL.inj(Nil{}, vs, ev)
      Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), vs, Nil{}, Equal.sym(List<&2, U32>, Nil{}, vs, e0))
    case Con{+e, +rest}:
      +mh = Cr.Cir.eval.in(in_func, e, st)
      +mt = Cr.Cir.eval.many(in_func, rest, st)
      +ev2 = E.inv.many.v(mh, mt, vs, ev)
      +ih = eval.many.len(rest, in_func, st, E.DL(mt), E.inv.many.t(mh, mt, vs, ev))
      Equal.trans(Nat, List.length(&2, U32, vs), 1n+List.length(&2, U32, E.DL(mt)), 1n+List.length(&2, Cr.Cir.Expr, rest),
        Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), vs, Con{E.D(mh), E.DL(mt)}, Equal.sym(List<&2, U32>, Con{E.D(mh), E.DL(mt)}, vs, ev2)),
        Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, E.DL(mt)), List.length(&2, Cr.Cir.Expr, rest), ih))

def set_many.head.if(ok: Bool, +rg1: List<&2, U32>, +r0: Nat, +v0: U32, +rg2: List<&2, U32>,
  e: {Cr.Cir.regs.set.if(ok, rg1, r0, v0) == Some{rg2} : Maybe<&2, List<&2, U32>>},
  eok: {Nat.is_lt(r0, List.length(&2, U32, rg1)) == ok : Bool}) ->
  {List.get(&2, U32, rg2, r0) == Some{v0} : Maybe<&2, U32>}:
  match ok:
    case False{}:
      Empty.absurd({List.get(&2, U32, rg2, r0) == Some{v0} : Maybe<&2, U32>}, E.none.someL(rg2, e))
    case True{}:
      +eq = E.someL.inj(List.set(&2, U32, rg1, r0, v0), rg2, e)
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, rg2, r0), List.get(&2, U32, List.set(&2, U32, rg1, r0, v0), r0), Some{v0},
        Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, r0), rg2, List.set(&2, U32, rg1, r0, v0),
          Equal.sym(List<&2, U32>, List.set(&2, U32, rg1, r0, v0), rg2, eq)),
        A.get.set(rg1, r0, v0, eok))

def set_many.head.go(m: Maybe<&2, List<&2, U32>>, +r0: Nat, +v0: U32, +rg2: List<&2, U32>,
  e: {Cr.Cir.regs.set_many.then(m, r0, v0) == Some{rg2} : Maybe<&2, List<&2, U32>>}) ->
  {List.get(&2, U32, rg2, r0) == Some{v0} : Maybe<&2, U32>}:
  match m:
    case None{}:
      Empty.absurd({List.get(&2, U32, rg2, r0) == Some{v0} : Maybe<&2, U32>}, E.none.someL(rg2, e))
    case Some{+rg1}:
      set_many.head.if(Nat.is_lt(r0, List.length(&2, U32, rg1)), rg1, r0, v0, rg2, e, {==})

def set_many.head(+rg: List<&2, U32>, +r0: Nat, +dr: List<&2, Nat>, +v0: U32, +vr: List<&2, U32>, +rg2: List<&2, U32>,
  e: {Cr.Cir.regs.set_many(rg, Con{r0, dr}, Con{v0, vr}) == Some{rg2} : Maybe<&2, List<&2, U32>>}) ->
  {List.get(&2, U32, rg2, r0) == Some{v0} : Maybe<&2, U32>}:
  set_many.head.go(Cr.Cir.regs.set_many(rg, dr, vr), r0, v0, rg2, e)

def or.f.r(b: Bool, h: {Bool.or(False{}, b) == True{} : Bool}) -> {b == True{} : Bool}:
  h

def callee.block.step(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +bt: Wa.Wasm.Blocktype, +q: Nat,
  +body: List<&2, Wa.Wasm.Instr>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  ebt: {Wa.Wasm.blocktype(ts, bt) == Some{Wa.Wasm.Type{0n, q}} : Maybe<&2, Wa.Wasm.Type>}) ->
  {S.msteps(1n, ts, fns, Q.Cfg([Wa.Wasm.Instr.block{bt, body}], Nil{}, q, Nil{}, loc, callers, M)) ==
    Q.Cfg(body, [OuterLbl(True{}, q)], q, Nil{}, loc, callers, M) : S.MStep}:
  %Equal.sym(Maybe<&2, Wa.Wasm.Type>, Wa.Wasm.blocktype(ts, bt), Some{Wa.Wasm.Type{0n, q}}, ebt) :
    {S.mstep.of(Wa.Wasm.step.block(_, None{}, body, Nil{}, Nil{}, q, Nil{}, loc, M), callers) ==
      Q.Cfg(body, [OuterLbl(True{}, q)], q, Nil{}, loc, callers, M) : S.MStep}
  {==}

def callee.end.steps(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +q: Nat, +rvals: List<&2, U32>,
  +loc2: List<&2, U32>, +Kpost: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat,
  +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  hq: {List.length(&2, U32, rvals) == q : Nat}) ->
  {S.msteps(2n, ts, fns, Q.Cfg(Nil{}, [OuterLbl(True{}, q)], q, List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), loc2,
    Con{Wa.Wasm.Frame{Kpost, ls, res, Nil{}, loc}, callers}, M)) ==
    Q.Cfg(Kpost, ls, res, List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), loc, callers, M) : S.MStep}:
  +rv = List.reverse(&2, U32, rvals)
  +eapp = A.app.nil(rv)
  +elen = Equal.trans(Nat, List.length(&2, U32, rv), List.length(&2, U32, rvals), q, A.rev.len(rvals), hq)
  +etk = Equal.trans(List<&2, U32>, List.take(&2, U32, rv, q), List.take(&2, U32, rv, List.length(&2, U32, rv)), rv,
    Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, rv, z), q, List.length(&2, U32, rv), Equal.sym(Nat, List.length(&2, U32, rv), q, elen)),
    A.take.len(rv))
  +eres = Equal.trans(List<&2, U32>, Wa.Wasm.results(rv, q), List.reverse(&2, U32, rv), rvals,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.reverse(&2, U32, z), List.take(&2, U32, rv, q), rv, etk),
    A.rev.rev(rvals))
  %Equal.sym(List<&2, U32>, List.append(&2, U32, rv, Nil{}), rv, eapp) :
    {S.msteps(2n, ts, fns, Q.Cfg(Nil{}, [OuterLbl(True{}, q)], q, _, loc2, Con{Wa.Wasm.Frame{Kpost, ls, res, Nil{}, loc}, callers}, M)) ==
      Q.Cfg(Kpost, ls, res, List.append(&2, U32, rv, Nil{}), loc, callers, M) : S.MStep}
  %Equal.sym(List<&2, U32>, Wa.Wasm.results(rv, q), rvals, eres) :
    {Q.Cfg(Kpost, ls, res, List.append(&2, U32, List.reverse(&2, U32, _), Nil{}), loc, callers, M) ==
      Q.Cfg(Kpost, ls, res, List.append(&2, U32, rv, Nil{}), loc, callers, M) : S.MStep}
  {==}

# Finishing an OOM return from a callee: pop foom (starting with 0) into dsts, then check_oom -> OomStep
def call.oom.finish(dsts: List<&2, Nat>, foom: List<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +on: U32, +R: Nat, +MX: U32, +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +M: Wa.Wasm.Memory,
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +hokd: {V.ok.regs(dsts, R) == True{} : Bool},
  +hlen: {List.length(&2, Nat, dsts) == List.length(&2, U32, foom) : Nat},
  +hz: {Cr.Cir.call.is_oom_vals(True{}, foom) == True{} : Bool}) ->
  {S.msteps(Nat.add(List.length(&2, Nat, dsts), Nat.add(5n, oom.steps(in_func, oom))), ts, fns,
    Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, True{}, dsts, oom, d, K)), ls, res,
      List.append(&2, U32, List.reverse(&2, U32, foom), Nil{}), loc, callers, M)) == OomStep(in_func, oom, callers, M) : S.MStep}:
  match dsts foom:
    case _ Nil{}:
      Empty.absurd({S.msteps(Nat.add(List.length(&2, Nat, dsts), Nat.add(5n, oom.steps(in_func, oom))), ts, fns,
        Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, True{}, dsts, oom, d, K)), ls, res, Nil{}, loc, callers, M)) == OomStep(in_func, oom, callers, M) : S.MStep},
        ft(hz))
    case Nil{} Con{+v0, +vr}:
      Empty.absurd({S.msteps(Nat.add(5n, oom.steps(in_func, oom)), ts, fns,
        Q.Cfg(K, ls, res, List.append(&2, U32, List.reverse(&2, U32, Con{v0, vr}), Nil{}), loc, callers, M)) == OomStep(in_func, oom, callers, M) : S.MStep},
        N.le_rw_l(0n, 1n+List.length(&2, U32, vr), 0n, hlen, Unit{}))
    case Con{+r0, +dr} Con{+v0, +vr}:
      +Kc = Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r0), oom, d, K)
      +rg2 = pops.rg(rg, Con{r0, dr}, Con{v0, vr})
      +loc2 = pops.loc(base, loc, Con{r0, dr}, Con{v0, vr})
      +em2 = pops.set_many(Con{r0, dr}, Con{v0, vr}, R, rg, sloc.len(in_func, base, a, n, on, R, rg, loc, hl), hokd, hlen)
      +ep = pops.steps(Con{r0, dr}, Con{v0, vr}, ts, fns, base, loc, Kc, ls, res, Nil{}, callers, M, hlen)
      +hl2 = pops.hl(Con{r0, dr}, Con{v0, vr}, in_func, base, a, n, on, R, MX, rg, loc, hR, hl, hokd, hlen)
      +hr0 = I.and.l(Nat.is_lt(r0, R), V.ok.regs(dr, R), hokd)
      +eg = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, rg2, r0), Some{v0}, Some{0},
        set_many.head(rg, r0, dr, v0, vr, rg2, em2),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, v0, 0, Y.U32.eq(v0, 0, hz)))
      +eo = check_oom.of(in_func, ts, fns, can_oom, base, oom, res, r0, d, K, ls, a, n, on, R, MX, rg2, loc2, callers, M, hr0, hR, hF, hco, hl2, hL, ej, eg)
      S.steps.then(1n+List.length(&2, Nat, dr), Nat.add(5n, oom.steps(in_func, oom)), ts, fns,
        Q.Cfg(Cr.Cir.code.pops(base, Con{r0, dr}, Kc), ls, res, List.append(&2, U32, List.reverse(&2, U32, Con{v0, vr}), Nil{}), loc, callers, M),
        Q.Cfg(Kc, ls, res, Nil{}, loc2, callers, M), OomStep(in_func, oom, callers, M), ep, eo)

def call.ret.z(z: Bool, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +R: Nat, +MX: U32, +P: Nat, +G: Nat,
  +r0: Nat, +rv0: U32, +rg2: List<&2, U32>, +loc2: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +cl2: Cr.Cir.Cells, +fr2: U32, +nx2: U32, +fi2: U32, +im2: U32, +pg2: U32, +lm2: U32, +inp2: List<&2, Word(8n)>, +ou2: List<&2, Word(8n)>, +on2: U32,
  +gs1: List<&2, Bool>, +m2: Wa.Wasm.Bytes, +X0: List<&2, Wa.Wasm.Instr>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +loc: List<&2, U32>, +N1: Nat,
  +e1: {S.msteps(N1, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r0), oom, d, K), ls, res, [], loc2, callers, Wa.Wasm.Memory{pg2, lm2, gs1, m2}) : S.MStep},
  +hr0: {Nat.is_lt(r0, R) == True{} : Bool}, +hR: N.Le(8n+R, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers), +hco: {can_oom == True{} : Bool},
  +hl2: StmtLoc(in_func, base, a, n, on2, R, rg2, loc2),
  +hI2: Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +eg: {List.get(&2, U32, rg2, r0) == Some{rv0} : Maybe<&2, U32>}, +ez: {U32.is_zero(rv0) == z : Bool}) ->
  SPost.to(Cr.Cir.exec.call.oom_check(z, Q.St(rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
    fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, m, P, G):
  match z:
    case True{}:
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M2 = {Wa.Wasm.Memory{pg2, lm2, gs1, m2} : Wa.Wasm.Memory}
      +Kc = Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r0), oom, d, K)
      +No = Nat.add(5n, oom.steps(in_func, oom))
      +eg0 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, rg2, r0), Some{rv0}, Some{0}, eg,
        Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, rv0, 0, Y.U32.eq(rv0, 0, ez)))
      +eo = check_oom.of(in_func, ts, fns, can_oom, base, oom, res, r0, d, K, ls, a, n, on2, R, MX, rg2, loc2, callers, M2, hr0, hR, hF, hco, hl2, hL, ej, eg0)
      (Nat.add(N1, No), (M2, S.steps.then(N1, No, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Kc, ls, res, [], loc2, callers, M2), OomStep(in_func, oom, callers, M2), e1, eo)))
    case False{}:
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M2 = {Wa.Wasm.Memory{pg2, lm2, gs1, m2} : Wa.Wasm.Memory}
      +Kc = Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r0), oom, d, K)
      +elg = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, loc2, U32.to_nat(Cr.Cir.l.of(base, r0))), List.get(&2, U32, rg2, r0), Some{rv0},
        E.loc.get(in_func, base, a, n, rg2, loc2, sloc.eloc(in_func, base, a, n, on2, R, rg2, loc2, hl2), r0, R, MX, hr0, hR), eg)
      +ene = {(%Equal.sym(Bool, U32.is_zero(rv0), False{}, ez) : {Bool.not(_) == True{} : Bool}; {==}) : {U32.is_ne(rv0, 0) == True{} : Bool}}
      +e2 = A.check_oom.nz(ts, fns, Cr.Cir.l.of(base, r0), rv0, oom, d, K, ls, res, loc2, callers, M2, elg, ene)
      (Nat.add(N1, 5n), (loc2, (m2, (S.steps.then(N1, 5n, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Kc, ls, res, [], loc2, callers, M2), Q.Cfg(K, ls, res, [], loc2, callers, M2), e1, e2), (hl2, hI2)))))

def call.ret.check.go(oom_zero: Bool, dsts: List<&2, Nat>, rvals: List<&2, U32>, +fu: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +R: Nat, +MX: U32, +P: Nat, +G: Nat,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +cl2: Cr.Cir.Cells, +fr2: U32, +nx2: U32, +fi2: U32, +im2: U32, +pg2: U32, +lm2: U32, +inp2: List<&2, Word(8n)>, +ou2: List<&2, Word(8n)>, +on2: U32,
  +gs1: List<&2, Bool>, +m2: Wa.Wasm.Bytes,
  +X0: List<&2, Wa.Wasm.Instr>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +N1: Nat,
  +e1: {S.msteps(N1, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K), ls, res, [], pops.loc(base, loc, dsts, rvals), callers, Wa.Wasm.Memory{pg2, lm2, gs1, m2}) : S.MStep},
  +em2: {Cr.Cir.regs.set_many(rg, dsts, rvals) == Some{pops.rg(rg, dsts, rvals)} : Maybe<&2, List<&2, U32>>},
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers),
  +hl2: StmtLoc(in_func, base, a, n, on2, R, pops.rg(rg, dsts, rvals), pops.loc(base, loc, dsts, rvals)),
  +hI2: Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +hokd: {V.ok.regs(dsts, R) == True{} : Bool},
  +hlen: {List.length(&2, Nat, dsts) == List.length(&2, U32, rvals) : Nat},
  +hco_or: {Bool.or(Bool.not(oom_zero), can_oom) == True{} : Bool}) ->
  SPost.to(Cr.Cir.exec.call.oom_check(Cr.Cir.call.is_oom_vals(oom_zero, rvals),
    Q.St(pops.rg(rg, dsts, rvals), cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
    fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, m, P, G):
  match oom_zero dsts rvals:
    case False{} _ _:
      (N1, (pops.loc(base, loc, dsts, rvals), (m2, (e1, (hl2, hI2)))))
    case True{} Nil{} Nil{}:
      (N1, (loc, (m2, (e1, (hl2, hI2)))))
    case True{} Nil{} Con{+rv0, +rvr}:
      Empty.absurd(SPost.to(Cr.Cir.exec.call.oom_check(U32.is_zero(rv0), Q.St(rg, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
        fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, m, P, G),
        N.le_rw_l(0n, 1n+List.length(&2, U32, rvr), 0n, hlen, Unit{}))
    case True{} Con{+r0, +dr} Nil{}:
      Empty.absurd(SPost.to(Cr.Cir.Out.next{Q.St(rg, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)},
        fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, m, P, G),
        N.le_rw_l(0n, 1n+List.length(&2, Nat, dr), 0n, Equal.sym(Nat, 1n+List.length(&2, Nat, dr), 0n, hlen), Unit{}))
    case True{} Con{+r0, +dr} Con{+rv0, +rvr}:
      +hr0 = I.and.l(Nat.is_lt(r0, R), V.ok.regs(dr, R), hokd)
      +hco = or.f.r(can_oom, hco_or)
      +rg2 = pops.rg(rg, Con{r0, dr}, Con{rv0, rvr})
      +loc2 = pops.loc(base, loc, Con{r0, dr}, Con{rv0, rvr})
      +eg = set_many.head(rg, r0, dr, rv0, rvr, rg2, em2)
      call.ret.z(U32.is_zero(rv0), fu, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, R, MX, P, G,
        r0, rv0, rg2, loc2, callers, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, gs1, m2, X0, pg, lm, gs, m, loc, N1, e1,
        hr0, hR, hF, hco, hl2, hI2, hL, ej, eg, {==})

# Normal return from a callee: pop rvals into dsts, then check call_oom
def call.ret.check(+oom_zero: Bool, +dsts: List<&2, Nat>, +rvals: List<&2, U32>, +fu: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +R: Nat, +MX: U32, +P: Nat, +G: Nat,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +frg2: List<&2, U32>, +cl2: Cr.Cir.Cells, +fr2: U32, +nx2: U32, +fi2: U32, +im2: U32, +pg2: U32, +lm2: U32, +inp2: List<&2, Word(8n)>, +ou2: List<&2, Word(8n)>, +on2: U32,
  +gs1: List<&2, Bool>, +m2: Wa.Wasm.Bytes,
  +X0: List<&2, Wa.Wasm.Instr>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +Npre: Nat,
  +epre: {S.msteps(Npre, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res,
      List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), loc, callers, Wa.Wasm.Memory{pg2, lm2, gs1, m2}) : S.MStep},
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers),
  +hl: StmtLoc(in_func, base, a, n, on2, R, rg, loc),
  +hI2: Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +hokd: {V.ok.regs(dsts, R) == True{} : Bool},
  +hlen: {List.length(&2, Nat, dsts) == List.length(&2, U32, rvals) : Nat},
  +hco_or: {Bool.or(Bool.not(oom_zero), can_oom) == True{} : Bool}) ->
  SPost.to(Cr.Cir.exec.call.store(Cr.Cir.regs.set_many(rg, dsts, rvals), oom_zero, rvals,
    Q.St(frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
    fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, m, P, G):
  +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
  +M2 = {Wa.Wasm.Memory{pg2, lm2, gs1, m2} : Wa.Wasm.Memory}
  +Koom = Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)
  +rg2 = pops.rg(rg, dsts, rvals)
  +loc2 = pops.loc(base, loc, dsts, rvals)
  +em2 = pops.set_many(dsts, rvals, R, rg, sloc.len(in_func, base, a, n, on2, R, rg, loc, hl), hokd, hlen)
  +ep = pops.steps(dsts, rvals, ts, fns, base, loc, Koom, ls, res, Nil{}, callers, M2, hlen)
  +hl2 = pops.hl(dsts, rvals, in_func, base, a, n, on2, R, MX, rg, loc, hR, hl, hokd, hlen)
  +e1 = S.steps.then(Npre, List.length(&2, Nat, dsts), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
    Q.Cfg(Cr.Cir.code.pops(base, dsts, Koom), ls, res, List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), loc, callers, M2),
    Q.Cfg(Koom, ls, res, [], loc2, callers, M2), epre, ep)
  +N1 = Nat.add(Npre, List.length(&2, Nat, dsts))
  %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.regs.set_many(rg, dsts, rvals), Some{rg2}, em2) :
    SPost.to(Cr.Cir.exec.call.store(_, oom_zero, rvals, Q.St(frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
      fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, m, P, G)
  call.ret.check.go(oom_zero, dsts, rvals, fu, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, R, MX, P, G,
    rg, loc, callers, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, gs1, m2, X0, pg, lm, gs, m, N1, e1, em2,
    hR, hF, hl2, hI2, hL, ej, hokd, hlen, hco_or)

def call.ret.eval(mr: Maybe<&2, List<&2, U32>>, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +R: Nat, +fregs: Nat, +MX: U32, +P: Nat, +G: Nat,
  +ret: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +frg2: List<&2, U32>, +cl2: Cr.Cir.Cells, +fr2: U32, +nx2: U32, +fi2: U32, +im2: U32, +pg2: U32, +lm2: U32,
  +inp2: List<&2, Word(8n)>, +ou2: List<&2, Word(8n)>, +on2: U32, +floc2: List<&2, U32>, +gs1: List<&2, Bool>, +m2: Wa.Wasm.Bytes,
  +X0: List<&2, Wa.Wasm.Instr>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +N1: Nat,
  +Kpost: List<&2, Wa.Wasm.Instr>, +eKp: {Kpost == Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)) : List<&2, Wa.Wasm.Instr>},
  +e1: {S.msteps(N1, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Cr.Cir.code.exprs(0, ret, []), [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))], List.length(&2, Cr.Cir.Expr, ret), [], floc2,
      Con{Wa.Wasm.Frame{Kpost, ls, res, [], loc}, callers}, Wa.Wasm.Memory{pg2, lm2, gs1, m2}) : S.MStep},
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hfR: N.Le(8n+fregs, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers),
  +hl: StmtLoc(in_func, base, a, n, on2, R, rg, loc),
  +hfl2: StmtLoc(True{}, 0, a, n, on2, fregs, frg2, floc2),
  +hI2: Q.Inv(P, G, a, n, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, m2),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +okret: {E.ok.exprs(ret, fregs) == True{} : Bool},
  +hokd: {V.ok.regs(dsts, R) == True{} : Bool},
  +hdq: {List.length(&2, Nat, dsts) == List.length(&2, Cr.Cir.Expr, ret) : Nat},
  +hco_or: {Bool.or(Bool.not(oom_zero), can_oom) == True{} : Bool},
  +ev: {Cr.Cir.eval.many(True{}, ret, Q.St(frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)) == mr : Maybe<&2, List<&2, U32>>}) ->
  SPost.to(Cr.Cir.exec.call.ret(mr, rg, dsts, oom_zero, Q.St(frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
    fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, m, P, G):
  match mr:
    case None{}: Unit{}
    case Some{+rvals}:
      +q = List.length(&2, Cr.Cir.Expr, ret)
      +cf = {Wa.Wasm.Frame{Kpost, ls, res, [], loc} : Wa.Wasm.Frame}
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +M2 = {Wa.Wasm.Memory{pg2, lm2, gs1, m2} : Wa.Wasm.Memory}
      +er = E.sim.exprs(ret, True{}, 0, frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, rvals, ev, fregs, MX, okret, hfR,
        ts, fns, [], [OuterLbl(True{}, q)], q, [], P, G, a, n, floc2, sloc.eloc(True{}, 0, a, n, on2, fregs, frg2, floc2, hfl2), Con{cf, callers}, gs1, m2, hI2, W, hW, hP, hG)
      +hq = eval.many.len(ret, True{}, Q.St(frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2), rvals, ev)
      +ee = callee.end.steps(ts, fns, q, rvals, floc2, Kpost, ls, res, loc, callers, M2, hq)
      +epre0 = S.steps.then(N1, Nat.add(E.cost.many(ret), 2n), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0),
        Q.Cfg(Cr.Cir.code.exprs(0, ret, []), [OuterLbl(True{}, q)], q, [], floc2, Con{cf, callers}, M2),
        Q.Cfg(Kpost, ls, res, List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), loc, callers, M2), e1,
        S.steps.then(E.cost.many(ret), 2n, ts, fns,
          Q.Cfg(Cr.Cir.code.exprs(0, ret, []), [OuterLbl(True{}, q)], q, [], floc2, Con{cf, callers}, M2),
          Q.Cfg([], [OuterLbl(True{}, q)], q, List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), floc2, Con{cf, callers}, M2),
          Q.Cfg(Kpost, ls, res, List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), loc, callers, M2), er, ee))
      +epre = {(%eKp : {S.msteps(Nat.add(N1, Nat.add(E.cost.many(ret), 2n)), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0)) ==
          Q.Cfg(_, ls, res, List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), loc, callers, M2) : S.MStep}; epre0) :
        {S.msteps(Nat.add(N1, Nat.add(E.cost.many(ret), 2n)), ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, M0)) ==
          Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res,
            List.append(&2, U32, List.reverse(&2, U32, rvals), Nil{}), loc, callers, M2) : S.MStep}}
      +hlen = Equal.trans(Nat, List.length(&2, Nat, dsts), q, List.length(&2, U32, rvals), hdq, Equal.sym(Nat, List.length(&2, U32, rvals), q, hq))
      call.ret.check(oom_zero, dsts, rvals, fu, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, R, MX, P, G,
        rg, loc, callers, frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, gs1, m2, X0, pg, lm, gs, m, Nat.add(N1, Nat.add(E.cost.many(ret), 2n)),
        epre, hR, hF, hl, hI2, hL, ej, hokd, hlen, hco_or)

def call.oom.ok(ok: Bool, +fu: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +on: U32, +R: Nat, +MX: U32, +P: Nat, +G: Nat,
  +dsts: List<&2, Nat>, +foom: List<&2, U32>, +oom_zero: Bool,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +X0: List<&2, Wa.Wasm.Instr>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +gs1: List<&2, Bool>, +m: Wa.Wasm.Bytes, +mm: Wa.Wasm.Memory, +N1: Nat,
  +e1: {S.msteps(N1, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res,
      List.append(&2, U32, List.reverse(&2, U32, foom), Nil{}), loc, callers, mm) : S.MStep},
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers),
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +hokd: {V.ok.regs(dsts, R) == True{} : Bool},
  +hco_or: {Bool.or(Bool.not(oom_zero), can_oom) == True{} : Bool},
  +eok: {oom_zero && Nat.is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts)) &&
    Cr.Cir.call.is_oom_vals(True{}, foom) && Cr.Cir.regs.all_in(List.length(&2, U32, rg), dsts) == ok : Bool}) ->
  SPost.to(Cr.Cir.exec.call.oom_ok(ok), fu, ts, fns, in_func, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, gs1, m, P, G):
  match ok:
    case False{}: Unit{}
    case True{}:
      +habc = I.and.l(oom_zero && Nat.is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts)) &&
        Cr.Cir.call.is_oom_vals(True{}, foom), Cr.Cir.regs.all_in(List.length(&2, U32, rg), dsts), eok)
      +hab = I.and.l(oom_zero && Nat.is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts)),
        Cr.Cir.call.is_oom_vals(True{}, foom), habc)
      +hz = I.and.r(oom_zero && Nat.is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts)),
        Cr.Cir.call.is_oom_vals(True{}, foom), habc)
      +h1 = I.and.l(oom_zero, Nat.is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts)), hab)
      +h2 = V.nat.eq_of_is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts),
        I.and.r(oom_zero, Nat.is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts)), hab))
      +hco = or.f.r(can_oom, (%h1 : {Bool.or(Bool.not(_), can_oom) == True{} : Bool}; hco_or))
      +e1t = {(%h1 : {S.msteps(N1, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
          Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, _, dsts, oom, d, K)), ls, res,
            List.append(&2, U32, List.reverse(&2, U32, foom), Nil{}), loc, callers, mm) : S.MStep}; e1) :
        {S.msteps(N1, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
          Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, True{}, dsts, oom, d, K)), ls, res,
            List.append(&2, U32, List.reverse(&2, U32, foom), Nil{}), loc, callers, mm) : S.MStep}}
      +N2 = Nat.add(List.length(&2, Nat, dsts), Nat.add(5n, oom.steps(in_func, oom)))
      +e2 = call.oom.finish(dsts, foom, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, on, R, MX, rg, loc, callers, mm,
        hR, hF, hco, hl, hL, ej, hokd, Equal.sym(Nat, List.length(&2, U32, foom), List.length(&2, Nat, dsts), h2), hz)
      (Nat.add(N1, N2), (mm, S.steps.then(N1, N2, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m}),
        Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, True{}, dsts, oom, d, K)), ls, res,
          List.append(&2, U32, List.reverse(&2, U32, foom), Nil{}), loc, callers, mm), OomStep(in_func, oom, callers, mm), e1t, e2)))

# Inside helper functions (in_func = True), Cir.exec.go never modifies outn

def st.on(st: Cr.Cir.State) -> U32:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, on}: on

def exec.on.out(o: Cr.Cir.Out, +on: U32) -> Data:
  match o:
    case Cr.Cir.Out.next{st2}: {st.on(st2) == on : U32}
    case Cr.Cir.Out.br{_, st2}: {st.on(st2) == on : U32}
    case _: Unit

def on.set.if(b: Bool, +rg: List<&2, U32>, +r: Nat, +v: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  exec.on.out(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(b, rg, r, v), Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), on):
  match b:
    case True{}: {==}
    case False{}: Unit{}

def on.set(+r: Nat, mv: Maybe<&2, U32>, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.set(r, mv, st), st.on(st)):
  match mv st:
    case None{} _: Unit{}
    case Some{+v} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      on.set.if(Nat.is_lt(r, List.length(&2, U32, rg)), rg, r, v, cl, fr, nx, fi, im, pg, lm, inp, ou, on)

def on.store.if(b: Bool, +k: Nat, +i: U32, +x: U32, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.store.if(b, k, i, x, st), st.on(st)):
  match b st:
    case True{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}
    case False{} _: Unit{}

def on.store(+k: Nat, mc: Maybe<&2, U32>, mv: Maybe<&2, U32>, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.store(k, mc, mv, st), st.on(st)):
  match mc mv st:
    case Some{+i} Some{+x} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      on.store.if(Cr.Cir.is_cell(i, im, fi, nx), k, i, x, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on))
    case Some{_} None{} _: Unit{}
    case None{} _ _: Unit{}

def on.pop.mc(mc: Maybe<&2, Cr.Cir.Cell>, +r: Nat, +fr: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  exec.on.out(Cr.Cir.exec.pop.if(True{}, r, mc, fr, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), on):
  match mc:
    case None{}: on.set(r, Some{fr}, Q.St(rg, cl, Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr)), nx, fi, im, pg, lm, inp, ou, on))
    case Some{cell}: on.set(r, Some{fr}, Q.St(rg, Cr.Cir.Cells.set(cl, fr, cell), Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr)), nx, fi, im, pg, lm, inp, ou, on))

def on.pop.if(b: Bool, +r: Nat, +mc: Maybe<&2, Cr.Cir.Cell>, +fr: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  exec.on.out(Cr.Cir.exec.pop.if(b, r, mc, fr, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)), on):
  match b:
    case False{}: Unit{}
    case True{}: on.pop.mc(mc, r, fr, rg, cl, nx, fi, im, pg, lm, inp, ou, on)

def on.bump.of(mp: Maybe<&2, U32>, +r: Nat, +c: Cr.Cir.Cell, +nx: U32, +st: Cr.Cir.State) ->
  exec.on.out(Cr.Cir.exec.bump.of(r, c, nx, st, mp), st.on(st)):
  match mp st:
    case None{} _: Unit{}
    case Some{p2} Cr.Cir.State{+rg, +cl, _, _, +fi, +im, _, +lm, +inp, +ou, +on}:
      on.set(r, Some{nx}, Q.St(rg, Cr.Cir.Cells.set(cl, nx, c), 0, U32.inc(nx), fi, im, p2, lm, inp, ou, on))

def on.bump.if(b: Bool, +r: Nat, +c: Cr.Cir.Cell, +nx: U32, +pg: U32, +lm: U32, +st: Cr.Cir.State) ->
  exec.on.out(Cr.Cir.exec.bump.if(b, r, c, nx, pg, lm, st), st.on(st)):
  match b:
    case False{}: Unit{}
    case True{}: on.bump.of(Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lm), r, c, nx, st)

def on.bump(b: Bool, +r: Nat, +c: Cr.Cir.Cell, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.bump(b, r, c, st), st.on(st)):
  match b st:
    case False{} _: Unit{}
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      on.bump.if(U32.is_lt(nx, 268435456), r, c, nx, pg, lm, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on))

def on.take(z: Bool, +r: Nat, +c: Cr.Cir.Cell, +mc: Maybe<&2, Cr.Cir.Cell>, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.take(z, r, c, mc, st), st.on(st)):
  match z st:
    case False{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      on.pop.if(Cr.Cir.is_cell(fr, im, fi, nx), r, mc, fr, rg, cl, nx, fi, im, pg, lm, inp, ou, on)
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      on.bump(Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(nx))), r, c, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on))

def on.make(+r: Nat, m0: Maybe<&2, U32>, m1: Maybe<&2, U32>, m2: Maybe<&2, U32>, m3: Maybe<&2, U32>, +st: Cr.Cir.State) ->
  exec.on.out(Cr.Cir.exec.make(r, m0, m1, m2, m3, st), st.on(st)):
  match m0 m1 m2 m3 st:
    case Some{+v0} Some{+v1} Some{+v2} Some{+v3} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      on.take(U32.is_zero(fr), r, Cr.Cir.Cell{v0, v1, v2, v3}, Some{Cr.Cir.Cell{v0, v1, v2, v3}}, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on))
    case None{} _ _ _ _: Unit{}
    case Some{_} None{} _ _ _: Unit{}
    case Some{_} Some{_} None{} _ _: Unit{}
    case Some{_} Some{_} Some{_} None{} _: Unit{}

def on.release.if(b: Bool, +i: U32, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.release.if(b, i, st), st.on(st)):
  match b st:
    case False{} _: Unit{}
    case True{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}: {==}

def on.release(mc: Maybe<&2, U32>, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.release(mc, st), st.on(st)):
  match mc st:
    case None{} _: Unit{}
    case Some{+i} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      on.release.if(Bool.and(Bool.not(U32.is_zero(i)), Cr.Cir.is_cell(i, im, fi, nx)), i, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on))

def on.then(o: Cr.Cir.Out, more: Cr.Cir.State -> Cr.Cir.Out, +on: U32,
  ho: exec.on.out(o, on), hm: @t: Cr.Cir.State -> exec.on.out(more(t), st.on(t))) ->
  exec.on.out(Cr.Cir.exec.then(o, more), on):
  match o:
    case Cr.Cir.Out.next{+t}:
      %ho : exec.on.out(more(t), _)
      hm(t)
    case Cr.Cir.Out.br{_, _}: ho
    case Cr.Cir.Out.halt{_, _}: Unit{}
    case Cr.Cir.Out.out_of_memory{}: Unit{}
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}: Unit{}

def on.nobr(o: Cr.Cir.Out, +on: U32, ho: exec.on.out(o, on)) -> exec.on.out(Cr.Cir.exec.no_br(o), on):
  match o:
    case Cr.Cir.Out.next{_}: ho
    case Cr.Cir.Out.br{_, _}: Unit{}
    case Cr.Cir.Out.halt{_, _}: Unit{}
    case Cr.Cir.Out.out_of_memory{}: Unit{}
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}: Unit{}

def on.if.z(z: Bool, yes: Unit -> Cr.Cir.Out, no: Unit -> Cr.Cir.Out, +on: U32,
  hy: exec.on.out(yes(Unit{}), on), hn: exec.on.out(no(Unit{}), on)) ->
  exec.on.out(Cr.Cir.exec.if.of(z, yes, no), on):
  match z:
    case False{}: hy
    case True{}: hn

def on.if(mc: Maybe<&2, U32>, yes: Unit -> Cr.Cir.Out, no: Unit -> Cr.Cir.Out, +on: U32,
  hy: exec.on.out(yes(Unit{}), on), hn: exec.on.out(no(Unit{}), on)) ->
  exec.on.out(Cr.Cir.exec.if(mc, yes, no), on):
  match mc:
    case None{}: Unit{}
    case Some{x}: on.if.z(U32.is_zero(x), yes, no, on, hy, hn)

def on.brd(k: Nat, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.br_depth(k, st), st.on(st)):
  match k:
    case 0n: {==}
    case 1n+_: {==}

def on.brt(mv: Maybe<&2, U32>, +nt: Nat, +st: Cr.Cir.State) -> exec.on.out(Cr.Cir.exec.br_table(mv, nt, st), st.on(st)):
  match mv:
    case None{}: Unit{}
    case Some{x}: on.brd(Cr.Cir.br_table.target(nt, x, 0n), st)

def on.arm.after(ob: Cr.Cir.Out, +rem: Nat, +on1: U32, +on: U32, hb: exec.on.out(ob, on1), ho: {on1 == on : U32}) ->
  exec.on.out(Cr.Cir.exec.arm.after(ob, rem), on):
  match ob:
    case Cr.Cir.Out.next{+t2}:
      +e2 = Equal.trans(U32, st.on(t2), on1, on, hb, ho)
      %e2 : exec.on.out(Cr.Cir.exec.br_depth(rem, t2), _)
      on.brd(rem, t2)
    case Cr.Cir.Out.br{k, +t2}:
      match k:
        case 0n: Equal.trans(U32, st.on(t2), on1, on, hb, ho)
        case 1n+_: Equal.trans(U32, st.on(t2), on1, on, hb, ho)
    case Cr.Cir.Out.halt{_, _}: Unit{}
    case Cr.Cir.Out.out_of_memory{}: Unit{}
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}: Unit{}

def on.arm(o: Cr.Cir.Out, +rem: Nat, more: Cr.Cir.State -> Cr.Cir.Out, +on: U32,
  ho: exec.on.out(o, on), hm: @t: Cr.Cir.State -> exec.on.out(more(t), st.on(t))) ->
  exec.on.out(Cr.Cir.exec.arm(o, rem, more), on):
  match o:
    case Cr.Cir.Out.next{+t}:
      on.arm.after(more(t), rem, st.on(t), on, hm(t), ho)
    case Cr.Cir.Out.br{k, _}:
      match k:
        case 0n: ho
        case 1n+_: ho
    case Cr.Cir.Out.halt{_, _}: Unit{}
    case Cr.Cir.Out.out_of_memory{}: Unit{}
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}: Unit{}

def on.exit_block(ob: Cr.Cir.Out, +on1: U32, +on: U32, hb: exec.on.out(ob, on1), ho: {on1 == on : U32}) ->
  exec.on.out(Cr.Cir.exec.exit_block(ob), on):
  match ob:
    case Cr.Cir.Out.next{+t2}: Equal.trans(U32, st.on(t2), on1, on, hb, ho)
    case Cr.Cir.Out.br{k, +t2}:
      match k:
        case 0n: Equal.trans(U32, st.on(t2), on1, on, hb, ho)
        case 1n+_: Equal.trans(U32, st.on(t2), on1, on, hb, ho)
    case Cr.Cir.Out.halt{_, _}: Unit{}
    case Cr.Cir.Out.out_of_memory{}: Unit{}
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}: Unit{}

def on.swend(o: Cr.Cir.Out, more: Cr.Cir.State -> Cr.Cir.Out, +on: U32,
  ho: exec.on.out(o, on), hm: @t: Cr.Cir.State -> exec.on.out(more(t), st.on(t))) ->
  exec.on.out(Cr.Cir.exec.switch_end(o, more), on):
  match o:
    case Cr.Cir.Out.next{+t}:
      on.exit_block(more(t), st.on(t), on, hm(t), ho)
    case Cr.Cir.Out.br{k, _}:
      match k:
        case 0n: ho
        case 1n+_: ho
    case Cr.Cir.Out.halt{_, _}: Unit{}
    case Cr.Cir.Out.out_of_memory{}: Unit{}
    case Cr.Cir.Out.trap{}: Unit{}
    case Cr.Cir.Out.not_done{}: Unit{}

def on.call.oom_check(b: Bool, +st: Cr.Cir.State, +on: U32, ho: {st.on(st) == on : U32}) ->
  exec.on.out(Cr.Cir.exec.call.oom_check(b, st), on):
  match b:
    case True{}: Unit{}
    case False{}: ho

def on.call.store(rs: Maybe<&2, List<&2, U32>>, +oz: Bool, +vs: List<&2, U32>, +st2: Cr.Cir.State, +on: U32, ho: {st.on(st2) == on : U32}) ->
  exec.on.out(Cr.Cir.exec.call.store(rs, oz, vs, st2), on):
  match rs st2:
    case Some{regs2} Cr.Cir.State{_, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}:
      on.call.oom_check(Cr.Cir.call.is_oom_vals(oz, vs), Q.St(regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2), on, ho)
    case None{} _: Unit{}

def on.call.ret(mr: Maybe<&2, List<&2, U32>>, +crg: List<&2, U32>, +dsts: List<&2, Nat>, +oz: Bool, +st2: Cr.Cir.State, +on: U32, ho: {st.on(st2) == on : U32}) ->
  exec.on.out(Cr.Cir.exec.call.ret(mr, crg, dsts, oz, st2), on):
  match mr:
    case None{}: Unit{}
    case Some{+vs}: on.call.store(Cr.Cir.regs.set_many(crg, dsts, vs), oz, vs, st2, on, ho)

def on.call.oom_ok(b: Bool, +on: U32) -> exec.on.out(Cr.Cir.exec.call.oom_ok(b), on):
  match b:
    case True{}: Unit{}
    case False{}: Unit{}

def on.call.done(o: Cr.Cir.Out, +ret: List<&2, Cr.Cir.Expr>, +foom: List<&2, U32>, +crg: List<&2, U32>,
  +dsts: List<&2, Nat>, +oz: Bool, +on: U32, ho: exec.on.out(o, on)) ->
  exec.on.out(Cr.Cir.exec.call.done(o, ret, foom, crg, dsts, oz), on):
  match o:
    case Cr.Cir.Out.next{+st2}:
      on.call.ret(Cr.Cir.eval.many(True{}, ret, st2), crg, dsts, oz, st2, on, ho)
    case Cr.Cir.Out.out_of_memory{}:
      on.call.oom_ok(oz && Nat.is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts)) &&
        Cr.Cir.call.is_oom_vals(True{}, foom) && Cr.Cir.regs.all_in(List.length(&2, U32, crg), dsts), on)
    case Cr.Cir.Out.not_done{}: Unit{}
    case Cr.Cir.Out.halt{_, _}: Unit{}
    case Cr.Cir.Out.br{_, _}: Unit{}
    case Cr.Cir.Out.trap{}: Unit{}

def on.call.run(ok: Bool, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +foom: List<&2, U32>,
  +vals: List<&2, U32>, +dsts: List<&2, Nat>, +oz: Bool, +st: Cr.Cir.State,
  ih: @cst: Cr.Cir.State -> exec.on.out(Cr.Cir.exec.go(f, funcs, True{}, body, cst), st.on(cst))) ->
  exec.on.out(Cr.Cir.exec.call.run(ok, p, fregs, body, ret, foom, vals, dsts, oz, st, b => cst => Cr.Cir.exec.go(f, funcs, True{}, b, cst)), st.on(st)):
  match ok st:
    case True{} Cr.Cir.State{+crg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +cst = Q.St(List.append(&2, U32, vals, List.replicate(U32, Nat.sub(fregs, p), 0)), cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      on.call.done(Cr.Cir.exec.go(f, funcs, True{}, body, cst), ret, foom, crg, dsts, oz, on, ih(cst))
    case False{} _: Unit{}

def on.call.of(mf: Maybe<&2, Cr.Cir.Func>, mvals: Maybe<&2, List<&2, U32>>, +f: Nat, +funcs: List<&2, Cr.Cir.Func>,
  +dsts: List<&2, Nat>, +oz: Bool, +st: Cr.Cir.State,
  ih: @body: Cr.Cir.Stmt -> @cst: Cr.Cir.State -> exec.on.out(Cr.Cir.exec.go(f, funcs, True{}, body, cst), st.on(cst))) ->
  exec.on.out(Cr.Cir.exec.call.of(mf, mvals, dsts, oz, st, b => cst => Cr.Cir.exec.go(f, funcs, True{}, b, cst)), st.on(st)):
  match mf mvals:
    case Some{Cr.Cir.Func{+p, +fregs, +body, +ret, +foom}} Some{+vals}:
      +ok = Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, fregs) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts))
      on.call.run(ok, f, funcs, p, fregs, body, ret, foom, vals, dsts, oz, st, cst => ih(body, cst))
    case None{} _: Unit{}
    case Some{_} None{}: Unit{}

def exec.in_func.on(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, s: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  exec.on.out(Cr.Cir.exec.go(fuel, funcs, True{}, s, st), st.on(st)):
  match fuel s:
    case _ Cr.Cir.Stmt.nop{}: {==}
    case _ Cr.Cir.Stmt.set{r, e}: on.set(r, Cr.Cir.eval.in(True{}, e, st), st)
    case _ Cr.Cir.Stmt.store{k, c, v}: on.store(k, Cr.Cir.eval.in(True{}, c, st), Cr.Cir.eval.in(True{}, v, st), st)
    case _ Cr.Cir.Stmt.alloc{r}:
      match st:
        case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
          on.take(U32.is_zero(fr), r, Cr.Cir.Cell.zero(), None{}, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on))
    case _ Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      on.make(r, Cr.Cir.eval.in(True{}, f0, st), Cr.Cir.eval.in(True{}, f1, st), Cr.Cir.eval.in(True{}, f2, st), Cr.Cir.eval.in(True{}, f3, st), st)
    case _ Cr.Cir.Stmt.release{c}: on.release(Cr.Cir.eval.in(True{}, c, st), st)
    case _ Cr.Cir.Stmt.emit{_}: Unit{}
    case _ Cr.Cir.Stmt.seq{+a, +b}:
      on.then(Cr.Cir.exec.go(fuel, funcs, True{}, a, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, b, t), st.on(st),
        exec.in_func.on(fuel, funcs, a, st), t => exec.in_func.on(fuel, funcs, b, t))
    case _ Cr.Cir.Stmt.if{+c, +t, +e}:
      on.nobr(Cr.Cir.exec.if(Cr.Cir.eval.in(True{}, c, st), u => Cr.Cir.exec.go(fuel, funcs, True{}, t, st), u => Cr.Cir.exec.go(fuel, funcs, True{}, e, st)),
        st.on(st), on.if(Cr.Cir.eval.in(True{}, c, st), u => Cr.Cir.exec.go(fuel, funcs, True{}, t, st), u => Cr.Cir.exec.go(fuel, funcs, True{}, e, st),
          st.on(st), exec.in_func.on(fuel, funcs, t, st), exec.in_func.on(fuel, funcs, e, st)))
    case _ Cr.Cir.Stmt.br_table{e, nt}:
      on.brt(Cr.Cir.eval.in(True{}, e, st), nt, st)
    case _ Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      on.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, body, t), st.on(st),
        exec.in_func.on(fuel, funcs, inner, st), t => exec.in_func.on(fuel, funcs, body, t))
    case _ Cr.Cir.Stmt.switch_end{+inner, +other}:
      on.swend(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t), st.on(st),
        exec.in_func.on(fuel, funcs, inner, st), t => exec.in_func.on(fuel, funcs, other, t))
    case 0n Cr.Cir.Stmt.while{_, _}: Unit{}
    case 1n+f Cr.Cir.Stmt.while{+c, +body}:
      on.if(Cr.Cir.eval.in(True{}, c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, True{}, body, st)), t => Cr.Cir.exec.go(f, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st}, st.on(st),
        on.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, True{}, body, st)), t => Cr.Cir.exec.go(f, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t),
          st.on(st), on.nobr(Cr.Cir.exec.go(f, funcs, True{}, body, st), st.on(st), exec.in_func.on(f, funcs, body, st)),
          t => exec.in_func.on(f, funcs, Cr.Cir.Stmt.while{c, body}, t)), {==})
    case 0n Cr.Cir.Stmt.call{_, _, _, _}: Unit{}
    case 1n+f Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      on.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Cr.Cir.eval.many(True{}, args, st), f, funcs, dsts, oz, st,
        b => cst => exec.in_func.on(f, funcs, b, cst))
    case _ Cr.Cir.Stmt.halt{_}: Unit{}

def call.done.inr(foom: List<&2, U32>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +on: U32, +R: Nat, +MX: U32, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +callee_regs: List<&2, U32>,
  +X0: List<&2, Wa.Wasm.Instr>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +Nenter: Nat, +Kpost: List<&2, Wa.Wasm.Instr>,
  +eKp: {Kpost == Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)) : List<&2, Wa.Wasm.Instr>},
  +eenter: {S.msteps(Nenter, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, [])), [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))],
      List.length(&2, Cr.Cir.Expr, ret), [], callee_regs, Con{Wa.Wasm.Frame{Kpost, ls, res, [], loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep},
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers), +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat}, +hokd: {V.ok.regs(dsts, R) == True{} : Bool},
  +hdq: {List.length(&2, Nat, dsts) == List.length(&2, Cr.Cir.Expr, ret) : Nat},
  +hco_or: {Bool.or(Bool.not(oom_zero), can_oom) == True{} : Bool},
  +hfoom_oz: {Bool.or(List.is_empty(&2, U32, foom), oom_zero) == True{} : Bool},
  +hok_oom: {V.ok.oom(foom, List.length(&2, Cr.Cir.Expr, ret)) == True{} : Bool},
  hco_f: {Bool.not(List.is_empty(&2, U32, foom)) == True{} : Bool}, +N2: Nat, +mm: Wa.Wasm.Memory, +kg: Nat,
  hg: {List.get(&2, Bool, gs, kg) == Some{False{}} : Maybe<&2, Bool>},
  eq: {S.msteps(N2, ts, fns, Q.Cfg(Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, [])),
    [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))], List.length(&2, Cr.Cir.Expr, ret), [], callee_regs,
    Con{Wa.Wasm.Frame{Kpost, ls, res, [], loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    OomStep(True{}, foom, Con{Wa.Wasm.Frame{Kpost, ls, res, [], loc}, callers}, mm) : S.MStep}) ->
  OOM(ts, fns, in_func, can_oom, oom, res, X0, ls, loc, callers, pg, lm, gs, m):
  match foom:
    case Nil{}:
      Empty.absurd(OOM(ts, fns, in_func, can_oom, oom, res, X0, ls, loc, callers, pg, lm, gs, m), ft(hco_f))
    case Con{+v0, +vr}:
      +q = List.length(&2, Cr.Cir.Expr, ret)
      +cf = {Wa.Wasm.Frame{Kpost, ls, res, [], loc} : Wa.Wasm.Frame}
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
      +C3 = Q.Cfg(Cr.Cir.code.stmt(0, Con{v0, vr}, body, 0n, Cr.Cir.code.exprs(0, ret, [])), [OuterLbl(True{}, q)], q, [], callee_regs, Con{cf, callers}, M0)
      +hoz = or.f.r(oom_zero, hfoom_oz)
      +hco = or.f.r(can_oom, (%hoz : {Bool.or(Bool.not(_), can_oom) == True{} : Bool}; hco_or))
      +hz = I.and.l(U32.is_zero(v0), Nat.is_eq(1n+List.length(&2, U32, vr), q), hok_oom)
      +hfq = V.nat.eq_of_is_eq(1n+List.length(&2, U32, vr), q, I.and.r(U32.is_zero(v0), Nat.is_eq(1n+List.length(&2, U32, vr), q), hok_oom))
      +hlen = Equal.trans(Nat, List.length(&2, Nat, dsts), q, 1n+List.length(&2, U32, vr), hdq, Equal.sym(Nat, 1n+List.length(&2, U32, vr), q, hfq))
      +e01 = S.steps.then(Nenter, N2, ts, fns, C0, C3,
        Q.Cfg(Kpost, ls, res, List.append(&2, U32, List.reverse(&2, U32, Con{v0, vr}), Nil{}), loc, callers, mm), eenter, eq)
      +e01b = {(%eKp : {S.msteps(Nat.add(Nenter, N2), ts, fns, C0) ==
          Q.Cfg(_, ls, res, List.append(&2, U32, List.reverse(&2, U32, Con{v0, vr}), Nil{}), loc, callers, mm) : S.MStep}; e01) :
        {S.msteps(Nat.add(Nenter, N2), ts, fns, C0) ==
          Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res,
            List.append(&2, U32, List.reverse(&2, U32, Con{v0, vr}), Nil{}), loc, callers, mm) : S.MStep}}
      +e01t = {(%hoz : {S.msteps(Nat.add(Nenter, N2), ts, fns, C0) ==
          Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, _, dsts, oom, d, K)), ls, res,
            List.append(&2, U32, List.reverse(&2, U32, Con{v0, vr}), Nil{}), loc, callers, mm) : S.MStep}; e01b) :
        {S.msteps(Nat.add(Nenter, N2), ts, fns, C0) ==
          Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, True{}, dsts, oom, d, K)), ls, res,
            List.append(&2, U32, List.reverse(&2, U32, Con{v0, vr}), Nil{}), loc, callers, mm) : S.MStep}}
      +N3 = Nat.add(List.length(&2, Nat, dsts), Nat.add(5n, oom.steps(in_func, oom)))
      +e3 = call.oom.finish(dsts, Con{v0, vr}, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, on, R, MX, rg, loc, callers, mm,
        hR, hF, hco, hl, hL, ej, hokd, hlen, hz)
      (hco, (Nat.add(Nat.add(Nenter, N2), N3), (mm, (kg, (hg, S.steps.then(Nat.add(Nenter, N2), N3, ts, fns, C0,
        Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, True{}, dsts, oom, d, K)), ls, res,
          List.append(&2, U32, List.reverse(&2, U32, Con{v0, vr}), Nil{}), loc, callers, mm),
        OomStep(in_func, oom, callers, mm), e01t, e3))))))

def call.done.step(+f: Nat, r: Cr.Cir.Out, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +on: U32, +R: Nat, +fregs: Nat, +MX: U32, +P: Nat, +G: Nat,
  +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +foom: List<&2, U32>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +callee_regs: List<&2, U32>, +X0: List<&2, Wa.Wasm.Instr>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +Nenter: Nat,
  +Kpost: List<&2, Wa.Wasm.Instr>, +eKp: {Kpost == Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)) : List<&2, Wa.Wasm.Instr>},
  +eenter: {S.msteps(Nenter, ts, fns, Q.Cfg(X0, ls, res, [], loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, [])), [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))],
      List.length(&2, Cr.Cir.Expr, ret), [], callee_regs, Con{Wa.Wasm.Frame{Kpost, ls, res, [], loc}, callers}, Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep},
  +hf_ent: N.Le(1n+f, Nat.add(Nenter, f)),
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hfR: N.Le(8n+fregs, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers),
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +okret: {E.ok.exprs(ret, fregs) == True{} : Bool},
  +hokd: {V.ok.regs(dsts, R) == True{} : Bool},
  +hdq: {List.length(&2, Nat, dsts) == List.length(&2, Cr.Cir.Expr, ret) : Nat},
  +hco_or: {Bool.or(Bool.not(oom_zero), can_oom) == True{} : Bool},
  +hfoom_oz: {Bool.or(List.is_empty(&2, U32, foom), oom_zero) == True{} : Bool},
  +hok_oom: {V.ok.oom(foom, List.length(&2, Cr.Cir.Expr, ret)) == True{} : Bool},
  +hon: exec.on.out(r, on),
  pb: GPost(r, f, ts, fns, True{}, Bool.not(List.is_empty(&2, U32, foom)), 0, foom, List.length(&2, Cr.Cir.Expr, ret), fregs,
    Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, [])),
    [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))],
    Cr.Cir.code.exprs(0, ret, []),
    [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))],
    a, n, callee_regs, Con{Wa.Wasm.Frame{Kpost, ls, res, [], loc}, callers}, pg, lm, gs, m, P, G)) ->
  GPost(Cr.Cir.exec.call.done(r, ret, foom, rg, dsts, oom_zero),
    1n+f, ts, fns, in_func, can_oom, base, oom, res, R, X0, ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match r:
    case Cr.Cir.Out.next{st2}:
      match st2:
        case Cr.Cir.State{+frg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match pb:
            case Inr{(hco_f, (+N2, (+mm, (+kg, (hg, eq)))))}:
              Inr{call.done.inr(foom, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, on, R, MX, body, ret, dsts, oom_zero,
                rg, loc, callers, callee_regs, X0, pg, lm, gs, m, Nenter, Kpost, eKp, eenter, hR, hF, hl, hL, ej, hokd, hdq, hco_or, hfoom_oz, hok_oom, hco_f, N2, mm, kg, hg, eq)}
            case Inl{(+k1, (+Nb, (+floc2, (+m2, (eqb, (hfl2, hI2))))))}:
              +q = List.length(&2, Cr.Cir.Expr, ret)
              +cf = {Wa.Wasm.Frame{Kpost, ls, res, [], loc} : Wa.Wasm.Frame}
              +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
              +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
              +C3 = Q.Cfg(Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, [])), [OuterLbl(True{}, q)], q, [], callee_regs, Con{cf, callers}, M0)
              +gs1 = S.Drop(k1, gs)
              +e1 = S.steps.then(Nenter, Nb, ts, fns, C0, C3,
                Q.Cfg(Cr.Cir.code.exprs(0, ret, []), [OuterLbl(True{}, q)], q, [], floc2, Con{cf, callers}, Wa.Wasm.Memory{pg2, lm2, gs1, m2}), eenter, eqb)
              +hl2 = {(%Equal.sym(U32, on2, on, hon) : StmtLoc(in_func, base, a, n, _, R, rg, loc); hl) : StmtLoc(in_func, base, a, n, on2, R, rg, loc)}
              Inl{(k1, call.ret.eval(Cr.Cir.eval.many(True{}, ret, Q.St(frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2)),
                1n+f, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, R, fregs, MX, P, G, ret, dsts, oom_zero,
                rg, loc, callers, frg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, floc2, gs1, m2, X0, pg, lm, gs, m, Nat.add(Nenter, Nb),
                Kpost, eKp, e1, hR, hfR, hF, hl2, hfl2, hI2, W, hW, hP, hG, hL, ej, okret, hokd, hdq, hco_or, {==}))}
    case Cr.Cir.Out.out_of_memory{}:
      match pb:
        case Inr{(hco_f, (+N2, (+mm, (+kg, (hg, eq)))))}:
          Inr{call.done.inr(foom, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, on, R, MX, body, ret, dsts, oom_zero,
            rg, loc, callers, callee_regs, X0, pg, lm, gs, m, Nenter, Kpost, eKp, eenter, hR, hF, hl, hL, ej, hokd, hdq, hco_or, hfoom_oz, hok_oom, hco_f, N2, mm, kg, hg, eq)}
        case Inl{(+k1, (+Nb, (+mm, eqb)))}:
          +q = List.length(&2, Cr.Cir.Expr, ret)
          +cf = {Wa.Wasm.Frame{Kpost, ls, res, [], loc} : Wa.Wasm.Frame}
          +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
          +C3 = Q.Cfg(Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, [])), [OuterLbl(True{}, q)], q, [], callee_regs, Con{cf, callers}, M0)
          +e10 = S.steps.then(Nenter, Nb, ts, fns, C0, C3,
            Q.Cfg(Kpost, ls, res, List.append(&2, U32, List.reverse(&2, U32, foom), Nil{}), loc, callers, mm), eenter, eqb)
          +e1 = {(%eKp : {S.msteps(Nat.add(Nenter, Nb), ts, fns, C0) ==
              Q.Cfg(_, ls, res, List.append(&2, U32, List.reverse(&2, U32, foom), Nil{}), loc, callers, mm) : S.MStep}; e10) :
            {S.msteps(Nat.add(Nenter, Nb), ts, fns, C0) ==
              Q.Cfg(Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res,
                List.append(&2, U32, List.reverse(&2, U32, foom), Nil{}), loc, callers, mm) : S.MStep}}
          Inl{(k1, call.oom.ok(oom_zero && Nat.is_eq(List.length(&2, U32, foom), List.length(&2, Nat, dsts)) &&
              Cr.Cir.call.is_oom_vals(True{}, foom) && Cr.Cir.regs.all_in(List.length(&2, U32, rg), dsts),
            1n+f, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, on, R, MX, P, G, dsts, foom, oom_zero,
            rg, loc, callers, X0, pg, lm, gs, S.Drop(k1, gs), m, mm, Nat.add(Nenter, Nb), e1, hR, hF, hl, hL, ej, hokd, hco_or, {==}))}
    case Cr.Cir.Out.not_done{}:
      match pb:
        case Inr{(hco_f, (+N2, (+mm, (+kg, (hg, eq)))))}:
          Inr{call.done.inr(foom, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, on, R, MX, body, ret, dsts, oom_zero,
            rg, loc, callers, callee_regs, X0, pg, lm, gs, m, Nenter, Kpost, eKp, eenter, hR, hF, hl, hL, ej, hokd, hdq, hco_or, hfoom_oz, hok_oom, hco_f, N2, mm, kg, hg, eq)}
        case Inl{(+k1, rb)}:
          +q = List.length(&2, Cr.Cir.Expr, ret)
          +cf = {Wa.Wasm.Frame{Kpost, ls, res, [], loc} : Wa.Wasm.Frame}
          +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
          +C0 = Q.Cfg(X0, ls, res, [], loc, callers, M0)
          +C3 = Q.Cfg(Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, [])), [OuterLbl(True{}, q)], q, [], callee_regs, Con{cf, callers}, M0)
          Inl{(k1, S.next.wrap(1n+f, f, Nenter, ts, fns, C0, C3, hf_ent, eenter, rb))}
    case Cr.Cir.Out.halt{_, _}: Inl{(0n, Unit{})}
    case Cr.Cir.Out.br{_, _}: Inl{(0n, Unit{})}
    case Cr.Cir.Out.trap{}: Inl{(0n, Unit{})}

def call.run.step(ok: Bool, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +R: Nat, +MX: U32, +MD: U32, +P: Nat, +G: Nat,
  +fn: U32, +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +foom: List<&2, U32>, +vals: List<&2, U32>,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers),
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +hfe: FuncEntry(ts, fns, funcs, MX, MD, U32.to_nat(fn), Cr.Cir.Func{p, fregs, body, ret, foom}),
  +okcall: {V.ok.call.of(Some{Cr.Cir.Func{p, fregs, body, ret, foom}}, in_func, can_oom, R, args, dsts, oom_zero) == True{} : Bool},
  +eva: {Cr.Cir.eval.many(in_func, args, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == Some{vals} : Maybe<&2, List<&2, U32>>},
  ih: @cst: List<&2, U32> -> @cloc: List<&2, U32> ->
    StmtLoc(True{}, 0, a, n, on, fregs, cst, cloc) ->
    FrameOK(True{}, Bool.not(List.is_empty(&2, U32, foom)), foom, List.length(&2, Cr.Cir.Expr, ret),
      Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res, [], loc}, callers}) ->
    {V.ok.stmt.go(True{}, Bool.not(List.is_empty(&2, U32, foom)), funcs, body, fregs, 0n) == True{} : Bool} ->
    N.Le(8n+fregs, U32.to_nat(MX)) ->
    N.Le(dep(body), U32.to_nat(MD)) ->
    GPost(Cr.Cir.exec.go(f, funcs, True{}, body, Q.St(cst, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
      f, ts, fns, True{}, Bool.not(List.is_empty(&2, U32, foom)), 0, foom, List.length(&2, Cr.Cir.Expr, ret), fregs,
      Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, [])),
      [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))],
      Cr.Cir.code.exprs(0, ret, []),
      [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))],
      a, n, cloc, Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res, [], loc}, callers},
      pg, lm, gs, m, P, G)) ->
  GPost(Cr.Cir.exec.call.run(ok, p, fregs, body, ret, foom, vals, dsts, oom_zero, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on),
    b => cst => Cr.Cir.exec.go(f, funcs, True{}, b, cst)),
    1n+f, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match ok:
    case False{}: Inl{(0n, Unit{})}
    case True{}:
      (+hokf, (+hfR, (+hfd, (+ti, (+bti, (+efat, (+etat, +ebt))))))) = hfe
      +q = List.length(&2, Cr.Cir.Expr, ret)
      # unpack okcall
      +oc_tail4 = (Bool.not(oom_zero) || can_oom) && (List.is_empty(&2, U32, foom) || oom_zero)
      +oc_tail3 = V.ok.regs(dsts, R) && oc_tail4
      +oc_tail2 = V.ok.exprs(in_func, args, R) && oc_tail3
      +oc_tail1 = Nat.is_eq(List.length(&2, Nat, dsts), q) && oc_tail2
      +hap = V.nat.eq_of_is_eq(List.length(&2, Cr.Cir.Expr, args), p, I.and.l(Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p), oc_tail1, okcall))
      +oc1 = I.and.r(Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p), oc_tail1, okcall)
      +hdq = V.nat.eq_of_is_eq(List.length(&2, Nat, dsts), q, I.and.l(Nat.is_eq(List.length(&2, Nat, dsts), q), oc_tail2, oc1))
      +oc2 = I.and.r(Nat.is_eq(List.length(&2, Nat, dsts), q), oc_tail2, oc1)
      +ok_args = vok.to.eoks(in_func, args, R, I.and.l(V.ok.exprs(in_func, args, R), oc_tail3, oc2))
      +oc3 = I.and.r(V.ok.exprs(in_func, args, R), oc_tail3, oc2)
      +hokd = I.and.l(V.ok.regs(dsts, R), oc_tail4, oc3)
      +oc4 = I.and.r(V.ok.regs(dsts, R), oc_tail4, oc3)
      +hco_or = I.and.l(Bool.or(Bool.not(oom_zero), can_oom), Bool.or(List.is_empty(&2, U32, foom), oom_zero), oc4)
      +hfoom_oz = I.and.r(Bool.or(Bool.not(oom_zero), can_oom), Bool.or(List.is_empty(&2, U32, foom), oom_zero), oc4)
      # unpack hokf
      +of_tail2 = V.ok.exprs(True{}, ret, fregs) && V.ok.stmt.go(True{}, Bool.not(List.is_empty(&2, U32, foom)), funcs, body, fregs, 0n)
      +of_tail1 = V.ok.oom(foom, q) && of_tail2
      +hp_le = N.toLe(p, fregs, I.and.l(Nat.is_le(p, fregs), of_tail1, hokf))
      +of1 = I.and.r(Nat.is_le(p, fregs), of_tail1, hokf)
      +hok_oom = I.and.l(V.ok.oom(foom, q), of_tail2, of1)
      +of2 = I.and.r(V.ok.oom(foom, q), of_tail2, of1)
      +okret = vok.to.eoks(True{}, ret, fregs, I.and.l(V.ok.exprs(True{}, ret, fregs), V.ok.stmt.go(True{}, Bool.not(List.is_empty(&2, U32, foom)), funcs, body, fregs, 0n), of2))
      +okbody = I.and.r(V.ok.exprs(True{}, ret, fregs), V.ok.stmt.go(True{}, Bool.not(List.is_empty(&2, U32, foom)), funcs, body, fregs, 0n), of2)
      # compute enter steps: eval args -> call -> block
      +Kpost = Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K))
      +Kcall = {Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Kpost} : List<&2, Wa.Wasm.Instr>}
      +X0 = Cr.Cir.code.exprs(base, args, Kcall)
      +M0 = {Wa.Wasm.Memory{pg, lm, gs, m} : Wa.Wasm.Memory}
      +rv = List.reverse(&2, U32, vals)
      +ea = E.sim.exprs(args, in_func, base, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, vals, eva, R, MX, ok_args, hR,
        ts, fns, Kcall, ls, res, Nil{}, P, G, a, n, loc, sloc.eloc(in_func, base, a, n, on, R, rg, loc, hl), callers, gs, m, hI, W, hW, hP, hG)
      +ea2 = {(%A.app.nil(rv) : {S.msteps(E.cost.many(args), ts, fns, Q.Cfg(X0, ls, res, Nil{}, loc, callers, M0)) == Q.Cfg(Kcall, ls, res, _, loc, callers, M0) : S.MStep}; ea) :
        {S.msteps(E.cost.many(args), ts, fns, Q.Cfg(X0, ls, res, Nil{}, loc, callers, M0)) == Q.Cfg(Kcall, ls, res, rv, loc, callers, M0) : S.MStep}}
      +hlv = Equal.trans(Nat, List.length(&2, U32, rv), List.length(&2, U32, vals), p, A.rev.len(vals),
        Equal.trans(Nat, List.length(&2, U32, vals), List.length(&2, Cr.Cir.Expr, args), p,
          eval.many.len(args, in_func, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on), vals, eva), hap))
      +etk = Equal.trans(List<&2, U32>, List.reverse(&2, U32, List.take(&2, U32, rv, p)), List.reverse(&2, U32, rv), vals,
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.reverse(&2, U32, z), List.take(&2, U32, rv, p), rv,
          Equal.trans(List<&2, U32>, List.take(&2, U32, rv, p), List.take(&2, U32, rv, List.length(&2, U32, rv)), rv,
            Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, rv, z), p, List.length(&2, U32, rv), Equal.sym(Nat, List.length(&2, U32, rv), p, hlv)),
            A.take.len(rv))), A.rev.rev(vals))
      +edr = Equal.trans(List<&2, U32>, List.drop(&2, U32, rv, p), List.drop(&2, U32, rv, List.length(&2, U32, rv)), Nil{},
        Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, rv, z), p, List.length(&2, U32, rv), Equal.sym(Nat, List.length(&2, U32, rv), p, hlv)),
        A.drop.len(rv))
      +bt = Cr.Cir.func.blocktype(q, bti)
      +Bf = Cr.Cir.code.stmt(0, foom, body, 0n, Cr.Cir.code.exprs(0, ret, []))
      +callee_regs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(fregs, p), 0))
      +cf = {Wa.Wasm.Frame{Kpost, ls, res, Nil{}, loc} : Wa.Wasm.Frame}
      +efat_fn = {(%V.u32.from_to(fn, fn, N.le_refl(U32.to_nat(fn))) :
          {Wa.Wasm.func.at(fns, U32.add(5, _)) == Some{Cr.Cir.func.compile(Cr.Cir.Func{p, fregs, body, ret, foom}, ti, bti)} : Maybe<&2, Wa.Wasm.Func>}; efat) :
        {Wa.Wasm.func.at(fns, U32.add(5, fn)) == Some{Cr.Cir.func.compile(Cr.Cir.Func{p, fregs, body, ret, foom}, ti, bti)} : Maybe<&2, Wa.Wasm.Func>}}
      +ecall0 = A.call.step(ts, fns, U32.add(5, fn), ti, Nat.sub(fregs, p), [Wa.Wasm.Instr.block{bt, Bf}], p, q,
        Kpost, ls, res, rv, loc, callers, M0, efat_fn, etat)
      +ecall1 = {(%etk : {S.msteps(1n, ts, fns, Q.Cfg(Kcall, ls, res, rv, loc, callers, M0)) ==
          Q.Cfg([Wa.Wasm.Instr.block{bt, Bf}], Nil{}, q, Nil{}, List.append(&2, U32, _, List.replicate(U32, Nat.sub(fregs, p), 0)),
            Con{Wa.Wasm.Frame{Kpost, ls, res, List.drop(&2, U32, rv, p), loc}, callers}, M0) : S.MStep}; ecall0) :
        {S.msteps(1n, ts, fns, Q.Cfg(Kcall, ls, res, rv, loc, callers, M0)) ==
          Q.Cfg([Wa.Wasm.Instr.block{bt, Bf}], Nil{}, q, Nil{}, callee_regs,
            Con{Wa.Wasm.Frame{Kpost, ls, res, List.drop(&2, U32, rv, p), loc}, callers}, M0) : S.MStep}}
      +ecall = {(%edr : {S.msteps(1n, ts, fns, Q.Cfg(Kcall, ls, res, rv, loc, callers, M0)) ==
          Q.Cfg([Wa.Wasm.Instr.block{bt, Bf}], Nil{}, q, Nil{}, callee_regs,
            Con{Wa.Wasm.Frame{Kpost, ls, res, _, loc}, callers}, M0) : S.MStep}; ecall1) :
        {S.msteps(1n, ts, fns, Q.Cfg(Kcall, ls, res, rv, loc, callers, M0)) ==
          Q.Cfg([Wa.Wasm.Instr.block{bt, Bf}], Nil{}, q, Nil{}, callee_regs, Con{cf, callers}, M0) : S.MStep}}
      +eblk = callee.block.step(ts, fns, bt, q, Bf, callee_regs, Con{cf, callers}, M0, ebt)
      +Nenter = Nat.add(E.cost.many(args), 2n)
      +eenter = S.steps.then(E.cost.many(args), 2n, ts, fns, Q.Cfg(X0, ls, res, Nil{}, loc, callers, M0),
        Q.Cfg(Kcall, ls, res, rv, loc, callers, M0), Q.Cfg(Bf, [OuterLbl(True{}, q)], q, Nil{}, callee_regs, Con{cf, callers}, M0), ea2,
        S.steps.then(1n, 1n, ts, fns, Q.Cfg(Kcall, ls, res, rv, loc, callers, M0),
          Q.Cfg([Wa.Wasm.Instr.block{bt, Bf}], Nil{}, q, Nil{}, callee_regs, Con{cf, callers}, M0),
          Q.Cfg(Bf, [OuterLbl(True{}, q)], q, Nil{}, callee_regs, Con{cf, callers}, M0), ecall, eblk))
      +hclen = Equal.trans(Nat, List.length(&2, U32, callee_regs), Nat.add(List.length(&2, U32, vals), List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))), fregs,
        len.app(U32, vals, List.replicate(U32, Nat.sub(fregs, p), 0)),
        Equal.trans(Nat, Nat.add(List.length(&2, U32, vals), List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))), Nat.add(p, Nat.sub(fregs, p)), fregs,
          Equal.trans(Nat, Nat.add(List.length(&2, U32, vals), List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))),
            Nat.add(p, List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))), Nat.add(p, Nat.sub(fregs, p)),
            Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))), List.length(&2, U32, vals), p,
              Equal.trans(Nat, List.length(&2, U32, vals), List.length(&2, Cr.Cir.Expr, args), p,
                eval.many.len(args, in_func, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on), vals, eva), hap)),
            Equal.cong(Nat, Nat, z => Nat.add(p, z), List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0)), Nat.sub(fregs, p), len.rep(U32, Nat.sub(fregs, p), 0))),
          V.nat.add_sub(p, fregs, hp_le)))
      +hfl : StmtLoc(True{}, 0, a, n, on, fregs, callee_regs, callee_regs) = ({==}, (hclen, {==}))
      +hFF : FrameOK(True{}, Bool.not(List.is_empty(&2, U32, foom)), foom, q, Con{cf, callers}) = ({==}, (hok_oom, (cf, (callers, {==}))))
      +hf_ent = N.le_rw_r(1n+f, Nat.add(E.cost.many(args), 2n+f), Nat.add(Nenter, f),
        Equal.sym(Nat, Nat.add(Nat.add(E.cost.many(args), 2n), f), Nat.add(E.cost.many(args), 2n+f), Z.add.assoc(E.cost.many(args), 2n, f)),
        N.le_trans(1n+f, 2n+f, Nat.add(E.cost.many(args), 2n+f), N.le_succ(1n+f, 1n+f, N.le_refl(1n+f)), N.le_add_l(E.cost.many(args), 2n+f)))
      +cst = Q.St(callee_regs, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      call.done.step(f, Cr.Cir.exec.go(f, funcs, True{}, body, cst), ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, on, R, fregs, MX, P, G,
        body, ret, foom, dsts, oom_zero, rg, loc, callers, callee_regs, X0, pg, lm, gs, m, Nenter, Kpost, {==}, eenter, hf_ent,
        hR, hfR, hF, hl, W, hW, hP, hG, hL, ej, okret, hokd, hdq, hco_or, hfoom_oz, hok_oom,
        exec.in_func.on(f, funcs, body, cst), ih(callee_regs, callee_regs, hfl, hFF, okbody, hfR, hfd))

def call.of.step(+f: Nat, mf: Maybe<&2, Cr.Cir.Func>, mvals: Maybe<&2, List<&2, U32>>,
  +funcs: List<&2, Cr.Cir.Func>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +MX: U32, +MD: U32, +hFS: FuncsOK(ts, fns, funcs, MX, MD),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +a: U32, +n: U32, +R: Nat, +P: Nat, +G: Nat,
  +fn: U32, +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +loc: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hF: FrameOK(in_func, can_oom, oom, res, callers),
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +ej: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +okcall: {V.ok.call.of(mf, in_func, can_oom, R, args, dsts, oom_zero) == True{} : Bool},
  +emf: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == mf : Maybe<&2, Cr.Cir.Func>},
  +eva: {Cr.Cir.eval.many(in_func, args, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)) == mvals : Maybe<&2, List<&2, U32>>},
  ih: @fregs: Nat -> @body: Cr.Cir.Stmt -> @fco: Bool -> @foom: List<&2, U32> -> @fres: Nat ->
    @fretK: List<&2, Wa.Wasm.Instr> -> @fls: List<&2, Wa.Wasm.Label> ->
    {List.drop(&2, Wa.Wasm.Label, fls, 0n) == [OuterLbl(True{}, fres)] : List<&2, Wa.Wasm.Label>} ->
    @cst: List<&2, U32> -> @cloc: List<&2, U32> ->
    StmtLoc(True{}, 0, a, n, on, fregs, cst, cloc) ->
    FrameOK(True{}, fco, foom, fres,
      Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res, [], loc}, callers}) ->
    {V.ok.stmt.go(True{}, fco, funcs, body, fregs, 0n) == True{} : Bool} ->
    N.Le(8n+fregs, U32.to_nat(MX)) ->
    N.Le(dep(body), U32.to_nat(MD)) ->
    GPost(Cr.Cir.exec.go(f, funcs, True{}, body, Q.St(cst, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
      f, ts, fns, True{}, fco, 0, foom, fres, fregs,
      Cr.Cir.code.stmt(0, foom, body, 0n, fretK), fls, fretK, fls,
      a, n, cloc, Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res, [], loc}, callers},
      pg, lm, gs, m, P, G)) ->
  GPost(Cr.Cir.exec.call.of(mf, mvals, dsts, oom_zero, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on),
    b => cst => Cr.Cir.exec.go(f, funcs, True{}, b, cst)),
    1n+f, ts, fns, in_func, can_oom, base, oom, res, R,
    Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match mf mvals:
    case None{} _: Inl{(0n, Unit{})}
    case Some{_} None{}: Inl{(0n, Unit{})}
    case Some{Cr.Cir.Func{+p, +fregs, +body, +ret, +foom}} Some{+vals}:
      +ok = Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, fregs) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts))
      call.run.step(ok, f, funcs, ts, fns, in_func, can_oom, base, oom, res, d, K, ls, a, n, R, MX, MD, P, G,
        fn, args, dsts, oom_zero, p, fregs, body, ret, foom, vals, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, loc, callers, gs, m,
        hR, hF, hl, hI, W, hW, hP, hG, hL, ej, funcs.ok.get(ts, fns, funcs, MX, MD, fn, Cr.Cir.Func{p, fregs, body, ret, foom}, hFS, emf), okcall, eva,
        cst => cloc => hfl => hFF => okb => hfR => hfd =>
          ih(fregs, body, Bool.not(List.is_empty(&2, U32, foom)), foom, List.length(&2, Cr.Cir.Expr, ret),
            Cr.Cir.code.exprs(0, ret, []), [OuterLbl(True{}, List.length(&2, Cr.Cir.Expr, ret))], {==},
            cst, cloc, hfl, hFF, okb, hfR, hfd))

# Main statement simulation theorem
# ---------------------------------

def dep.arm.inner(+d: Nat, +rem: Nat, +x: Nat, +y: Nat, +MD: U32,
  h: N.Le(Nat.add(d, 1n+Nat.add(rem, Nat.add(x, y))), U32.to_nat(MD))) -> N.Le(Nat.add(1n+d, x), U32.to_nat(MD)):
  dep.seq.l(1n+d, x, y, MD, dep.seq.r(1n+d, rem, Nat.add(x, y), MD, dep.one(d, Nat.add(rem, Nat.add(x, y)), MD, h)))

def dep.arm.body(+d: Nat, +rem: Nat, +x: Nat, +y: Nat, +MD: U32,
  h: N.Le(Nat.add(d, 1n+Nat.add(rem, Nat.add(x, y))), U32.to_nat(MD))) -> N.Le(Nat.add(1n+d, y), U32.to_nat(MD)):
  dep.seq.r(1n+d, x, y, MD, dep.seq.r(1n+d, rem, Nat.add(x, y), MD, dep.one(d, Nat.add(rem, Nat.add(x, y)), MD, h)))

def dep.arm.rem(+d: Nat, +rem: Nat, +x: Nat, +y: Nat, +MD: U32,
  h: N.Le(Nat.add(d, 1n+Nat.add(rem, Nat.add(x, y))), U32.to_nat(MD))) -> {U32.to_nat(U32.from_nat(rem)) == rem : Nat}:
  M.tofrom(rem, MD, N.le_trans(rem, Nat.add(1n+d, rem), U32.to_nat(MD), N.le_add_l(1n+d, rem),
    dep.seq.l(1n+d, rem, Nat.add(x, y), MD, dep.one(d, Nat.add(rem, Nat.add(x, y)), MD, h))))

def dep.sw.inner(+d: Nat, +x: Nat, +y: Nat, +MD: U32,
  h: N.Le(Nat.add(d, 1n+Nat.add(x, y)), U32.to_nat(MD))) -> N.Le(Nat.add(1n+d, x), U32.to_nat(MD)):
  dep.seq.l(1n+d, x, y, MD, dep.one(d, Nat.add(x, y), MD, h))

def dep.sw.other(+d: Nat, +x: Nat, +y: Nat, +MD: U32,
  h: N.Le(Nat.add(d, 1n+Nat.add(x, y)), U32.to_nat(MD))) -> N.Le(Nat.add(1n+d, y), U32.to_nat(MD)):
  dep.seq.r(1n+d, x, y, MD, dep.one(d, Nat.add(x, y), MD, h))

def sim.stmt.go(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +MX: U32, +MD: U32, +hBI: A.Builtins(ts, fns), +hFS: FuncsOK(ts, fns, funcs, MX, MD),
  +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +res: Nat, s: Cr.Cir.Stmt,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +d: Nat, +K: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>,
  +hL: {List.drop(&2, Wa.Wasm.Label, ls, d) == [OuterLbl(in_func, res)] : List<&2, Wa.Wasm.Label>},
  +R: Nat, +P: Nat, +G: Nat, +a: U32, +n: U32, +loc: List<&2, U32>,
  +hl: StmtLoc(in_func, base, a, n, on, R, rg, loc),
  +callers: List<&2, Wa.Wasm.Frame>, +hF: FrameOK(in_func, can_oom, oom, res, callers),
  +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +ok: {V.ok.stmt.go(in_func, can_oom, funcs, s, R, d) == True{} : Bool},
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hd: N.Le(Nat.add(d, dep(s)), U32.to_nat(MD))) ->
  GPost(Cr.Cir.exec.go(fuel, funcs, in_func, s, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fuel, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, s, d, K), ls, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G):
  match fuel s:
    case _ Cr.Cir.Stmt.nop{}:
      Inl{(0n, (0n, (loc, (m, ({==}, (hl, hI))))))}
    case _ Cr.Cir.Stmt.set{+r, +e}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +hr = I.and.l(Nat.is_lt(r, R), V.ok.expr.in(in_func, e, R), ok)
      +oke = vok.to.eok(in_func, e, R, I.and.r(Nat.is_lt(r, R), V.ok.expr.in(in_func, e, R), ok))
      set.of(fuel, Cr.Cir.eval.in(in_func, e, st), ts, fns, in_func, can_oom, base, oom, res, r, e,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG, hr, oke, {==})
    case _ Cr.Cir.Stmt.store{+k, +c, +v}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +hk = I.and.l(Nat.is_le(k, 3n), Bool.and(V.ok.expr.in(in_func, c, R), V.ok.expr.in(in_func, v, R)), ok)
      +okcv = I.and.r(Nat.is_le(k, 3n), Bool.and(V.ok.expr.in(in_func, c, R), V.ok.expr.in(in_func, v, R)), ok)
      +okc = vok.to.eok(in_func, c, R, I.and.l(V.ok.expr.in(in_func, c, R), V.ok.expr.in(in_func, v, R), okcv))
      +okv = vok.to.eok(in_func, v, R, I.and.r(V.ok.expr.in(in_func, c, R), V.ok.expr.in(in_func, v, R), okcv))
      Inl{(0n, store.of(fuel, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), ts, fns, in_func, base, oom, res, k, c, v,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG, hk, okc, okv, {==}, {==}))}
    case _ Cr.Cir.Stmt.alloc{+r}:
      +hco = I.and.l(can_oom, Nat.is_lt(r, R), ok)
      +hr = I.and.r(can_oom, Nat.is_lt(r, R), ok)
      sim.alloc.go(fuel, U32.is_zero(fr), ts, fns, hBI, in_func, can_oom, base, oom, res, r,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, dep.k2(d, MD, hd), {==})
    case _ Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +mt4 = V.ok.expr.in(in_func, f2, R) && V.ok.expr.in(in_func, f3, R)
      +mt3 = V.ok.expr.in(in_func, f1, R) && mt4
      +mt2 = V.ok.expr.in(in_func, f0, R) && mt3
      +mt1 = Nat.is_lt(r, R) && mt2
      +hco = I.and.l(can_oom, mt1, ok)
      +om1 = I.and.r(can_oom, mt1, ok)
      +hr = I.and.l(Nat.is_lt(r, R), mt2, om1)
      +om2 = I.and.r(Nat.is_lt(r, R), mt2, om1)
      +ok0 = vok.to.eok(in_func, f0, R, I.and.l(V.ok.expr.in(in_func, f0, R), mt3, om2))
      +om3 = I.and.r(V.ok.expr.in(in_func, f0, R), mt3, om2)
      +ok1 = vok.to.eok(in_func, f1, R, I.and.l(V.ok.expr.in(in_func, f1, R), mt4, om3))
      +om4 = I.and.r(V.ok.expr.in(in_func, f1, R), mt4, om3)
      +ok2 = vok.to.eok(in_func, f2, R, I.and.l(V.ok.expr.in(in_func, f2, R), V.ok.expr.in(in_func, f3, R), om4))
      +ok3 = vok.to.eok(in_func, f3, R, I.and.r(V.ok.expr.in(in_func, f2, R), V.ok.expr.in(in_func, f3, R), om4))
      make.of(fuel, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st), Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st),
        ts, fns, hBI, in_func, can_oom, base, oom, res, r, f0, f1, f2, f3,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        hr, hF, hco, hL, dep.k2(d, MD, hd), ok0, ok1, ok2, ok3, {==}, {==}, {==}, {==})
    case _ Cr.Cir.Stmt.release{+c}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      Inl{(0n, release.of(fuel, Cr.Cir.eval.in(in_func, c, st), ts, fns, hBI, in_func, base, oom, res, c,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        vok.to.eok(in_func, c, R, ok), {==}))}
    case _ Cr.Cir.Stmt.emit{+v}:
      +okv = vok.to.eok(in_func, v, R, I.and.r(Bool.not(in_func), V.ok.expr.in(in_func, v, R), ok))
      sim.emit.in(in_func, fuel, ts, fns, can_oom, base, oom, res, v, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on,
        d, K, ls, hL, R, MX, hR, MD, P, G, a, n, loc, hl, callers, hF, gs, m, hI, W, hW, hP, hG, okv, hd)
    case _ Cr.Cir.Stmt.seq{+s1, +s2}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +ok1 = I.and.l(V.ok.stmt.go(in_func, can_oom, funcs, s1, R, d), V.ok.stmt.go(in_func, can_oom, funcs, s2, R, d), ok)
      +ok2 = I.and.r(V.ok.stmt.go(in_func, can_oom, funcs, s1, R, d), V.ok.stmt.go(in_func, can_oom, funcs, s2, R, d), ok)
      +K2 = Cr.Cir.code.stmt(base, oom, s2, d, K)
      +p1 = sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, s1,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K2, ls, hL, R, P, G, a, n, loc, hl, callers, hF, gs, m, hI, W, hW, hP, hG,
        ok1, hR, dep.seq.l(d, dep(s1), dep(s2), MD, hd))
      gpost.then(Cr.Cir.exec.go(fuel, funcs, in_func, s1, st), t => Cr.Cir.exec.go(fuel, funcs, in_func, s2, t),
        fuel, ts, fns, in_func, can_oom, base, oom, res, R, Cr.Cir.code.stmt(base, oom, s1, d, K2), ls, K2, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G, p1,
        rg2 => cl2 => fr2 => nx2 => fi2 => im2 => pg2 => lm2 => inp2 => ou2 => on2 => loc2 => m2 => gs1 => hl2 => hI2 =>
          sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, s2,
            rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, d, K, ls, hL, R, P, G, a, n, loc2, hl2, callers, hF, gs1, m2, hI2, W, hW, hP, hG,
            ok2, hR, dep.seq.r(d, dep(s1), dep(s2), MD, hd)))
    case _ Cr.Cir.Stmt.if{+c, +t, +e}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +ift = V.ok.stmt.go(in_func, can_oom, funcs, t, R, 2n+d) && V.ok.stmt.go(in_func, can_oom, funcs, e, R, 1n+d)
      +okc = vok.to.eok(in_func, c, R, I.and.l(V.ok.expr.in(in_func, c, R), ift, ok))
      +okte = I.and.r(V.ok.expr.in(in_func, c, R), ift, ok)
      +okt = I.and.l(V.ok.stmt.go(in_func, can_oom, funcs, t, R, 2n+d), V.ok.stmt.go(in_func, can_oom, funcs, e, R, 1n+d), okte)
      +oke = I.and.r(V.ok.stmt.go(in_func, can_oom, funcs, t, R, 2n+d), V.ok.stmt.go(in_func, can_oom, funcs, e, R, 1n+d), okte)
      +LS1 = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +LS2 = {Con{Wa.Wasm.Label{0n, None{}, Cr.Cir.code.stmt(base, oom, e, 1n+d, []), 0n}, LS1} : List<&2, Wa.Wasm.Label>}
      +pt = sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, t,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, 2n+d, [Wa.Wasm.Instr.br{1}], LS2, hL, R, P, G, a, n, loc, hl, callers, hF, gs, m, hI, W, hW, hP, hG,
        okt, hR, dep.if.t(d, dep(t), dep(e), MD, hd))
      +pe = sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, e,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, 1n+d, [], LS1, hL, R, P, G, a, n, loc, hl, callers, hF, gs, m, hI, W, hW, hP, hG,
        oke, hR, dep.if.e(d, dep(t), dep(e), MD, hd))
      if.of(fuel, Cr.Cir.eval.in(in_func, c, st), ts, fns, in_func, can_oom, base, oom, res, c, t, e,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        okc, {==}, Cr.Cir.exec.go(fuel, funcs, in_func, t, st), Cr.Cir.exec.go(fuel, funcs, in_func, e, st), pt, pe)
    case _ Cr.Cir.Stmt.br_table{+e, +nt}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +oke = vok.to.eok(in_func, e, R, I.and.r(Nat.is_le(nt, d), V.ok.expr.in(in_func, e, R), ok))
      br_table.of(fuel, Cr.Cir.eval.in(in_func, e, st), ts, fns, in_func, can_oom, base, oom, res, e, nt,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, MD, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        oke, hd, {==})
    case _ Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +armt = V.ok.stmt.go(in_func, can_oom, funcs, inner, R, 1n+d) && V.ok.stmt.go(in_func, can_oom, funcs, body, R, 1n+d)
      +okib = I.and.r(Nat.is_le(rem, d), armt, ok)
      +oki = I.and.l(V.ok.stmt.go(in_func, can_oom, funcs, inner, R, 1n+d), V.ok.stmt.go(in_func, can_oom, funcs, body, R, 1n+d), okib)
      +okb = I.and.r(V.ok.stmt.go(in_func, can_oom, funcs, inner, R, 1n+d), V.ok.stmt.go(in_func, can_oom, funcs, body, R, 1n+d), okib)
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +Kb = Cr.Cir.code.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}])
      +Xi = Cr.Cir.code.stmt(base, oom, inner, 1n+d, Kb)
      +p1 = sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, inner,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, 1n+d, Kb, LS, hL, R, P, G, a, n, loc, hl, callers, hF, gs, m, hI, W, hW, hP, hG,
        oki, hR, dep.arm.inner(d, rem, dep(inner), dep(body), MD, hd))
      gpost.arm(Cr.Cir.exec.go(fuel, funcs, in_func, inner, st), t => Cr.Cir.exec.go(fuel, funcs, in_func, body, t), rem, fuel,
        ts, fns, in_func, can_oom, base, oom, res, R, Con{Cr.Cir.i.block(Xi), K}, Xi, Kb, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G,
        {==}, dep.arm.rem(d, rem, dep(inner), dep(body), MD, hd), p1,
        rg2 => cl2 => fr2 => nx2 => fi2 => im2 => pg2 => lm2 => inp2 => ou2 => on2 => loc2 => m2 => gs1 => hl2 => hI2 =>
          sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, body,
            rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}], LS, hL,
            R, P, G, a, n, loc2, hl2, callers, hF, gs1, m2, hI2, W, hW, hP, hG,
            okb, hR, dep.arm.body(d, rem, dep(inner), dep(body), MD, hd)))
    case _ Cr.Cir.Stmt.switch_end{+inner, +other}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +oki = I.and.l(V.ok.stmt.go(in_func, can_oom, funcs, inner, R, 1n+d), V.ok.stmt.go(in_func, can_oom, funcs, other, R, 1n+d), ok)
      +oko = I.and.r(V.ok.stmt.go(in_func, can_oom, funcs, inner, R, 1n+d), V.ok.stmt.go(in_func, can_oom, funcs, other, R, 1n+d), ok)
      +LS = {Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls} : List<&2, Wa.Wasm.Label>}
      +Kb = Cr.Cir.code.stmt(base, oom, other, 1n+d, [])
      +Xi = Cr.Cir.code.stmt(base, oom, inner, 1n+d, Kb)
      +p1 = sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, inner,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, 1n+d, Kb, LS, hL, R, P, G, a, n, loc, hl, callers, hF, gs, m, hI, W, hW, hP, hG,
        oki, hR, dep.sw.inner(d, dep(inner), dep(other), MD, hd))
      gpost.switch_end(Cr.Cir.exec.go(fuel, funcs, in_func, inner, st), t => Cr.Cir.exec.go(fuel, funcs, in_func, other, t), fuel,
        ts, fns, in_func, can_oom, base, oom, res, R, Con{Cr.Cir.i.block(Xi), K}, Xi, Kb, K, ls, a, n, loc, callers, pg, lm, gs, m, P, G, {==}, p1,
        rg2 => cl2 => fr2 => nx2 => fi2 => im2 => pg2 => lm2 => inp2 => ou2 => on2 => loc2 => m2 => gs1 => hl2 => hI2 =>
          sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, other,
            rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, 1n+d, [], LS, hL,
            R, P, G, a, n, loc2, hl2, callers, hF, gs1, m2, hI2, W, hW, hP, hG,
            oko, hR, dep.sw.other(d, dep(inner), dep(other), MD, hd)))
    case 0n Cr.Cir.Stmt.while{_, _}:
      Inl{(0n, Unit{})}
    case 1n+f Cr.Cir.Stmt.while{+c, +body}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      +okc = vok.to.eok(in_func, c, R, I.and.l(V.ok.expr.in(in_func, c, R), V.ok.stmt.go(in_func, can_oom, funcs, body, R, 2n+d), ok))
      +okb = I.and.r(V.ok.expr.in(in_func, c, R), V.ok.stmt.go(in_func, can_oom, funcs, body, R, 2n+d), ok)
      +Xb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
      +B = Cr.Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Xb}})
      +LS2 = {Con{Wa.Wasm.Label{0n, Some{B}, [], 0n}, Con{Wa.Wasm.Label{0n, None{}, K, 0n}, ls}} : List<&2, Wa.Wasm.Label>}
      +pb = sim.stmt.go(f, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, body,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, 2n+d, [Wa.Wasm.Instr.br{0}], LS2, hL, R, P, G, a, n, loc, hl, callers, hF, gs, m, hI, W, hW, hP, hG,
        okb, hR, dep.two(d, dep(body), MD, hd))
      while.of(f, Cr.Cir.eval.in(in_func, c, st), funcs, ts, fns, in_func, can_oom, base, oom, res, c, body,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, d, K, ls, R, MX, hR, P, G, a, n, loc, hl, callers, gs, m, hI, W, hW, hP, hG,
        okc, {==}, Cr.Cir.exec.go(f, funcs, in_func, body, st), pb,
        rg2 => cl2 => fr2 => nx2 => fi2 => im2 => pg2 => lm2 => inp2 => ou2 => on2 => loc2 => m2 => gs1 => hl2 => hI2 =>
          sim.stmt.go(f, funcs, ts, fns, MX, MD, hBI, hFS, in_func, can_oom, base, oom, res, Cr.Cir.Stmt.while{c, body},
            rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2, d, K, ls, hL, R, P, G, a, n, loc2, hl2, callers, hF, gs1, m2, hI2, W, hW, hP, hG,
            ok, hR, hd))
    case 0n Cr.Cir.Stmt.call{_, _, _, _}:
      Inl{(0n, Unit{})}
    case 1n+f Cr.Cir.Stmt.call{+fn, +args, +dsts, +oom_zero}:
      +st = Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)
      call.of.step(f, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Cr.Cir.eval.many(in_func, args, st),
        funcs, ts, fns, MX, MD, hFS, in_func, can_oom, base, oom, res, d, K, ls, a, n, R, P, G, fn, args, dsts, oom_zero,
        rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, loc, callers, gs, m, hR, hF, hl, hI, W, hW, hP, hG, hL, dep.k2(d, MD, hd), ok, {==}, {==},
        fregs => body => fco => foom => fres => fretK => fls => hflL => cst => cloc => hfl => hFF => okb => hfR => hfd =>
          sim.stmt.go(f, funcs, ts, fns, MX, MD, hBI, hFS, True{}, fco, 0, foom, fres, body,
            cst, cl, fr, nx, fi, im, pg, lm, inp, ou, on, 0n, fretK, fls, hflL,
            fregs, P, G, a, n, cloc, hfl, Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, K)), ls, res, [], loc}, callers},
            hFF, gs, m, hI, W, hW, hP, hG, okb, hfR, hfd))
    case _ Cr.Cir.Stmt.halt{+s0}:
      sim.halt.in(in_func, fuel, ts, fns, can_oom, base, oom, res, s0, rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on,
        d, K, ls, hL, R, MD, P, G, a, n, loc, hl, callers, hF, gs, m, hI, W, hW, hP, hG, hd)

# Top-level wrapper for run (in_func = False, can_oom = True, base = 8, oom = [], res = 1n, d = 0n, ls = [RL()], callers = Nil{})
def sim.stmt(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +MX: U32, +MD: U32, +hBI: A.Builtins(ts, fns), +hFS: FuncsOK(ts, fns, funcs, MX, MD), s: Cr.Cir.Stmt,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +K: List<&2, Wa.Wasm.Instr>, +R: Nat, +P: Nat, +G: Nat,
  +a: U32, +n: U32, +nx0: U32, +t: U32, +nd: U32, +ad: U32,
  +hlen: {List.length(&2, U32, rg) == R : Nat},
  +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +ok: {V.ok.stmt.with(funcs, s, R) == True{} : Bool},
  +hR: N.Le(8n+R, U32.to_nat(MX)), +hd: N.Le(dep(s), U32.to_nat(MD))) ->
  GPost(Cr.Cir.exec.with(fuel, funcs, s, Q.St(rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on)),
    fuel, ts, fns, False{}, True{}, 8, [], 1n, R, Cr.Cir.code.stmt(8, [], s, 0n, K), [RL()], K, [RL()],
    a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), Nil{}, pg, lm, gs, m, P, G):
  sim.stmt.go(fuel, funcs, ts, fns, MX, MD, hBI, hFS, False{}, True{}, 8, [], 1n, s,
    rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on, 0n, K, [RL()], {==},
    R, P, G, a, n, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), ({==}, (hlen, (nx0, (t, (nd, (ad, {==})))))),
    Nil{}, ({==}, ({==}, ({==}, {==}))), gs, m, hI, W, hW, hP, hG, ok, hR, hd)
