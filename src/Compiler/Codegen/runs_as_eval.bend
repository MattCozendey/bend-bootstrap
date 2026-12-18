# compiler: Layer C top-level semantic bridge for Codegen
# =======================================================
#
# Discharges the 4 Layer B/C obligations of src/Compiler/proof.bend
# (cg.safe, cg.sound, cg.complete, cg.memory) for Cg.compile(ds), connecting
# Codegen/sem_spec.bend (CgH, Bound, TermBound, DispatchOk) and
# Machine/memory/impl.bend to Cir.result.with and Eval/impl.bend.
#
# Structure:
#   1. Definitions: CgTrie/CgMeta/CgExtra/CgFuncs/CgCells, closed CgResult
#      wrapper, CgMInv/CgJ/CgIn, round & loop postconditions (partial + total).
#   2. Lower-level obligations (5 interfaces for sem_image / sem_dispatch /
#      sem_round: cg.dispatch.ok, cg.input.spec, cg.input.mem, cg.round.safe,
#      cg.round.tot).
#   3. Proved Eval / CSteps / TermBound / Eval.stuck meta-theory.
#   4. Proved image-length, Start, Start.ok, input.need, need.lim, and
#      CgBudget <= Program.need bridges (reusing Codegen/proof.bend's
#      cg.cells.len and Machine/memory/impl.bend).
#   5. Proved loop partial correctness (cg.post, cg.run.post).
#   6. Proved unified total termination + memory loop (cg.mem_loop,
#      cg.run.done, cg.run.mem).
#   7. Proved top-level exports: cg.safe, cg.sound, cg.complete, cg.memory.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Wasm/impl.bend as Wa
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Cir/simulation_memory_bytes.bend as SB
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/memory/impl.bend as MeI
import ../Machine/moves/spec.bend as Mv
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as CgP
import ./sem_spec.bend as SS
import ./sem_image.bend as Img
import ./sem_loop.bend as SL
import ./sem_round.bend as SR
import ./sem_wire.bend as Wr
import ../Machine/moves/round_any.bend as RA
import ./sem_imgcg.bend as SIC
import ./sem_round_disp.bend as RD

# =============================================================================
# 1. Definitions & Invariants
# =============================================================================

# The compile-loop projections are sem_loop's, by name: comparing two unreduced
# copies of them makes the kernel evaluate Mc.Img.prims
def CgTrie(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  SL.sl.cg(ds)

def CgMeta(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Img.SI.meta(ds)

def CgExtra(+ds: List<&2, Bk.Def>) -> List<&2, Cr.Cir.Func>:
  SL.sl.extra(ds)

# CgFuncs and CgCells match on the book first: on a variable book a conversion
# stops at the call and never unfolds Cg.compile (.eq gives the content)
def CgFuncs(+ds: List<&2, Bk.Def>) -> List<&2, Cr.Cir.Func>:
  match ds:
    case Nil{}:
      CgS.Result.funcs(Cg.Cg.compile([]))
    case Con{+d, +rest}:
      CgS.Result.funcs(Cg.Cg.compile(Con{d, rest}))

def CgFuncs.eq(+ds: List<&2, Bk.Def>) -> {CgFuncs(ds) == CgS.Result.funcs(Cg.Cg.compile(ds)) : List<&2, Cr.Cir.Func>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      {==}

def CgCells(+ds: List<&2, Bk.Def>) -> List<&2, Cr.Cir.Cell>:
  match ds:
    case Nil{}:
      CgS.Result.cells(Cg.Cg.compile([]))
    case Con{+d, +rest}:
      CgS.Result.cells(Cg.Cg.compile(Con{d, rest}))

def CgCells.eq(+ds: List<&2, Bk.Def>) -> {CgCells(ds) == CgS.Result.cells(Cg.Cg.compile(ds)) : List<&2, Cr.Cir.Cell>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      {==}

# Closed 1-arg Cir.result.with wrapper on Cg.Result (keeps checking O(1))
def CgResult.of(r: Cg.Cg.Result) -> Nat -> List<&2, Word(8n)> -> U32 -> Wa.Wasm.Outcome:
  match r:
    case Cg.Cg.Result{funcs, cells}:
      n => i => m => Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, i, m)

def CgResult(+n: Nat, r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32) -> Wa.Wasm.Outcome:
  CgResult.of(r)(n, i, m)

def CgLoop() -> Cr.Cir.Stmt:
  Mc.M.while(Mc.M.c(1), Mc.Mach.round())

def CgRest() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0)), CgLoop()])

def CgTail() -> Cr.Cir.Stmt:
  Mc.M.do([CgLoop()])

def CgSt0(+cells: List<&2, Cr.Cir.Cell>, +first: U32, +k: U32, +pg: U32, +lim: U32, +i: List<&2, Word(8n)>) -> Cr.Cir.State:
  I.St0(Mc.Mach.regs(), cells, first, k, pg, lim, i)

def CgSt0.eq(+cells: List<&2, Cr.Cir.Cell>, +first: U32, +k: U32, +pg: U32, +lim: U32, +i: List<&2, Word(8n)>) ->
  {I.St0(Mc.Mach.regs(), cells, first, k, pg, lim, i) == CgSt0(cells, first, k, pg, lim, i) : Cr.Cir.State}:
  {==}

def cg.cells.sl(+ds: List<&2, Bk.Def>) -> {CgCells(ds) == SL.sl.cells(ds) : List<&2, Cr.Cir.Cell>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      {==}

# I.Start on CgCells(ds), moved to an equal cell list
def cg.start.to(
  +ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +e: {CgCells(ds) == cells : List<&2, Cr.Cir.Cell>},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}:
  %e : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}
  s

def cg.start.unf(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {I.Start(CgS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}:
  cg.start.to(ds, CgS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first, CgCells.eq(ds), s)

# The equations of cg.res.split, on CgFuncs and CgCells
def cg.ef(+ds: List<&2, Bk.Def>, +funcs: List<&2, Cr.Cir.Func>,
  +ef: {CgS.Result.funcs(Cg.Cg.compile(ds)) == funcs : List<&2, Cr.Cir.Func>}) -> {CgFuncs(ds) == funcs : List<&2, Cr.Cir.Func>}:
  Equal.trans(List<&2, Cr.Cir.Func>, CgFuncs(ds), CgS.Result.funcs(Cg.Cg.compile(ds)), funcs, CgFuncs.eq(ds), ef)

def cg.ec(+ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>,
  +ec: {CgS.Result.cells(Cg.Cg.compile(ds)) == cells : List<&2, Cr.Cir.Cell>}) -> {CgCells(ds) == cells : List<&2, Cr.Cir.Cell>}:
  Equal.trans(List<&2, Cr.Cir.Cell>, CgCells(ds), CgS.Result.cells(Cg.Cg.compile(ds)), cells, CgCells.eq(ds), ec)

# Codegen-aware machine state invariant (mirrors R.MInv with SS.CgH)
def CgMInv(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, s: A.AS) -> Bool:
  match s:
    case A.AS{ret, t, fs}:
      R.MInv.mode(st, ret) &&
        SS.CgH(x, meta, Mc.Mach.regs(), st, Hp.V.Live(st),
          [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], Lg.St.reg(st, Mc.R.sp()), fs, [])

# The loop invariant: the VM's R.MInv on the real state (Hp.V.ref.prim leaves the
# codegen meta above a Ref's prim id free), and what am.ok asks
def CgJ(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS) -> Bool:
  R.MInv(x, st, s) && A.AS.ok0(Hp.Cx.ds(x), s)

def CgIn(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State) -> Bool:
  Img.SI.CgIn(ds, i, k, first, st)

# Budget for one Codegen round under Bound.fin{..., cap}: covers both
# compiled-function cells (I.Cells.bytes(first, cap)) and VM moves/output (Me.Budget)
def CgBudget(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat) -> Nat:
  Nat.max(I.Cells.bytes(Hp.Cx.fi(x), cap), Me.Budget(x, st, s))

# Memory preservation of a round under cap
def CgNext.mem(+st: Cr.Cir.State, +cap: Nat, +u: Cr.Cir.State) -> Bool:
  Nat.is_le(Me.Stat(u), Me.Stat(st)) &&
    Nat.is_le(Me.Mem.cells(u), Nat.max(Me.Mem.cells(st), cap))

def CgP2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def CgStpB(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, -m: Nat) -> Data:
  {C.CSteps(1n+m, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>}

def CgAdm.any.body(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS, +u: Cr.Cir.State, -s2: A.AS) -> Data:
  CgP2({CgJ(x, meta, u, s2) == True{} : Bool},
    CgP2({A.AS.term(s2) == A.AS.term(s) : Bk.Term}, {Nat.is_lt(A.AS.w(s2), A.AS.w(s)) == True{} : Bool}))

def CgStp.any.body(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS, +u: Cr.Cir.State, -s2: A.AS) -> Data:
  CgP2({CgJ(x, meta, u, s2) == True{} : Bool},
    Sigma<&2, &2, Nat, CgStpB(Hp.Cx.ds(x), A.AS.term(s), A.AS.term(s2))>)

# Partial-correctness round outcomes (Bound.any): admin move, (1+m)-step move,
# or stuck-to-stuck transition (from DispatchPost.of case 2n)
def CgAdm.any(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS, +u: Cr.Cir.State) -> Data:
  Sigma<&2, &2, A.AS, CgAdm.any.body(x, meta, s, u)>

def CgStp.any(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS, +u: Cr.Cir.State) -> Data:
  Sigma<&2, &2, A.AS, CgStp.any.body(x, meta, s, u)>

def CgStuck.any(+x: Hp.Cx, +meta: Mc.Img.Trie, +u: Cr.Cir.State) -> Type:
  &s2:A.AS -> {CgJ(x, meta, u, s2) == True{} : Bool} & SS.Eval.stuck(Hp.Cx.ds(x), A.AS.term(s2))

def CgRnd.any(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS, +u: Cr.Cir.State) -> Type:
  Or(CgAdm.any(x, meta, s, u), Or(CgStp.any(x, meta, s, u), CgStuck.any(x, meta, u)))

def CgAdm.fin.body(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +u: Cr.Cir.State, -s2: A.AS) -> Data:
  CgP2({CgJ(x, meta, u, s2) == True{} : Bool},
    CgP2({CgNext.mem(st, cap, u) == True{} : Bool},
      CgP2({A.AS.term(s2) == A.AS.term(s) : Bk.Term}, {Nat.is_lt(A.AS.w(s2), A.AS.w(s)) == True{} : Bool})))

def CgStp.fin.body(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +u: Cr.Cir.State, -s2: A.AS) -> Data:
  CgP2({CgJ(x, meta, u, s2) == True{} : Bool},
    CgP2({CgNext.mem(st, cap, u) == True{} : Bool},
      Sigma<&2, &2, Nat, CgStpB(Hp.Cx.ds(x), A.AS.term(s), A.AS.term(s2))>))

# Total-termination + memory-bounded round outcomes (Bound.fin)
def CgAdm.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +u: Cr.Cir.State) -> Data:
  Sigma<&2, &2, A.AS, CgAdm.fin.body(x, meta, st, s, cap, u)>

def CgStp.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +u: Cr.Cir.State) -> Data:
  Sigma<&2, &2, A.AS, CgStp.fin.body(x, meta, st, s, cap, u)>

def CgRnd.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +u: Cr.Cir.State) -> Type:
  Or(CgAdm.fin(x, meta, st, s, cap, u), CgStp.fin(x, meta, st, s, cap, u))

# Halt outcomes (identical to Machine/moves.bend's Asm.HR0 / Asm.HR / Asm.HE)
def CgHR0(+ds: List<&2, Bk.Def>, +u: Bk.Term, +k: U32, +st2: Cr.Cir.State) -> Type:
  Or(CgP2({k == 0 : U32}, CgP2({C.CStep(ds, u) == None{} : Maybe<Bk.Term>},
      {Pg.Program.result(ds, Some{u}) == Some{List.reverse(&2, Word(8n), Lg.St.out(st2))} : Maybe<&2, List<&2, Word(8n)>>})),
    CgP2({k == 2 : U32}, CgP2({C.CStep(ds, u) == None{} : Maybe<Bk.Term>},
      {Pg.Program.result(ds, Some{u}) == None{} : Maybe<&2, List<&2, Word(8n)>>})))

def CgHR(+ds: List<&2, Bk.Def>, +t: Bk.Term, +k: U32, +st2: Cr.Cir.State) -> Type:
  &m:Nat -> &u:Bk.Term -> {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)

def CgHE.res(+ds: List<&2, Bk.Def>, +t: Bk.Term, +out: List<&2, Word(8n)>, -n: Nat) -> Data:
  {Pg.Program.result(ds, C.CSteps(n, ds, Some{t})) == Some{List.reverse(&2, Word(8n), out)} : Maybe<&2, List<&2, Word(8n)>>}

def CgHE(+ds: List<&2, Bk.Def>, +t: Bk.Term, +k: U32, +st2: Cr.Cir.State) -> Type:
  Or(CgP2({k == 0 : U32}, Sigma<&2, &2, Nat, CgHE.res(ds, t, Lg.St.out(st2))>), {k == 2 : U32})

# Partial-correctness judgment for a single round at arbitrary fuel p
def CgRoundOut(o: Cr.Cir.Out, Q: Cr.Cir.State -> Type, H: U32 -> Cr.Cir.State -> Type) -> Type:
  match o:
    case Cr.Cir.Out.next{u}:
      Q(u)
    case Cr.Cir.Out.br{_, _}:
      Empty
    case Cr.Cir.Out.halt{k, st2}:
      H(k, st2)
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.trap{}:
      Empty
    case Cr.Cir.Out.not_done{}:
      Unit

# Partial-correctness judgment for the main while loop at arbitrary fuel
def CgPs(o: Cr.Cir.Out, H: U32 -> Cr.Cir.State -> Type) -> Type:
  match o:
    case Cr.Cir.Out.next{_}:
      Empty
    case Cr.Cir.Out.br{_, _}:
      Empty
    case Cr.Cir.Out.halt{s, st}:
      H(s, st)
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.trap{}:
      Empty
    case Cr.Cir.Out.not_done{}:
      Unit

def CgOom(no_oom: Bool) -> Data:
  match no_oom:
    case True{}:
      Empty
    case False{}:
      Unit

def CgGood(+no_oom: Bool, +o: List<&2, Word(8n)>, r: Cr.Cir.Out) -> Data:
  match r:
    case Cr.Cir.Out.next{_}:
      Empty
    case Cr.Cir.Out.br{_, _}:
      Empty
    case Cr.Cir.Out.halt{s, st}:
      CgP2({s == 0 : U32}, {List.reverse(&2, Word(8n), Lg.St.out(st)) == o : List<&2, Word(8n)>})
    case Cr.Cir.Out.out_of_memory{}:
      CgOom(no_oom)
    case Cr.Cir.Out.trap{}:
      Empty
    case Cr.Cir.Out.not_done{}:
      Empty

# Run-level and state-level memory invariants for the unified termination loop
def CgMf(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32,
  +first: U32, +n: Nat, +c: Nat
) -> Bool:
  I.Start(cells, i, m, k, len, pg, lim, first) && Nat.is_le(c, 6144n)

def CgMs(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +c: Nat, +jj: Nat, +st: Cr.Cir.State, +s: A.AS
) -> Bool:
  C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) &&
    Nat.is_eq(Lg.Lim(st), Lg.Lim(CgSt0(cells, first, k, pg, lim, i))) &&
    Nat.is_le(Me.Stat(st), c) &&
    Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, Pg.Program.largest(p, i, n)))

# =============================================================================
# 2. Lower-Level Codegen Obligations (interfaces for sem_dispatch / sem_round / sem_image)
# =============================================================================

# Obligation 1 (sem_tree + sem_dispatch): Cg.compile(ds) builds a valid DispatchOk
# The body of every def that the compile loop commits follows ST.BodyOk
# (sem_expr's main theorem, for the final meta and the final function table)
def cg.bodies.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> SL.sl.BodyOks(I.Cx.of(ds, k, first), Img.SI.meta(ds), SL.sl.extra(ds), SL.sl.reqs(ds)):
  Wr.wr.bodies.ok(p, ds, i, m, k, len, pg, lim, first, rd, small, cg.start.unf(ds, i, m, k, len, pg, lim, first, s))

def cg.dispatch.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> SS.DispatchOk(I.Cx.of(ds, k, first), CgMeta(ds), CgExtra(ds), CgTrie(ds)):
  SL.sl.dispatch.ok(p, ds, i, m, k, len, pg, lim, first, CgMeta(ds), cg.bodies.ok(p, ds, i, m, k, len, pg, lim, first, rd, small, s), rd, small,
    cg.start.to(ds, SL.sl.cells(ds), i, m, k, len, pg, lim, first, cg.cells.sl(ds), s))

# Obligation 2 (sem_image + routines/input): M.input establishes CgIn on CgCells/CgFuncs
def cg.input.spec(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> Lg.Tot.with(CgFuncs(ds), Mc.M.input(), CgSt0(CgCells(ds), first, k, pg, lim, i),
  R.Input.budget(first, i), st => {CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No):
  +RF = CgS.Result.funcs(Cg.Cg.compile(ds))
  +RC = CgS.Result.cells(Cg.Cg.compile(ds))
  %Equal.sym(List<&2, Cr.Cir.Func>, CgFuncs(ds), RF, CgFuncs.eq(ds)) : Lg.Tot.with(_, Mc.M.input(), CgSt0(CgCells(ds), first, k, pg, lim, i),
    R.Input.budget(first, i), st => {Img.SI.CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No)
  %Equal.sym(List<&2, Cr.Cir.Cell>, CgCells(ds), RC, CgCells.eq(ds)) : Lg.Tot.with(RF, Mc.M.input(), CgSt0(_, first, k, pg, lim, i),
    R.Input.budget(first, i), st => {Img.SI.CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No)
  %CgSt0.eq(RC, first, k, pg, lim, i) : Lg.Tot.with(RF, Mc.M.input(), _,
    R.Input.budget(first, i), st => {Img.SI.CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No)
  Img.cg.input.spec(p, ds, i, m, k, len, pg, lim, first, rd, small, cg.start.unf(ds, i, m, k, len, pg, lim, first, s))

# Obligation 3 (sem_image + memory): M.input keeps cache <= 6144 and own cells <= Peak
def cg.input.mem(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +f: Nat, +st: Cr.Cir.State,
  +e: {Cr.Cir.exec.with(f, CgFuncs(ds), Mc.M.input(), CgSt0(CgCells(ds), first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out}
) -> {Nat.is_le(Me.Stat(R.Mode0(st)), 6144n) &&
  Nat.is_le(Me.Mem.cells(R.Mode0(st)), Me.Peak(ds, Me.Stat(R.Mode0(st)), Pg.Program.largest(p, i, n))) == True{} : Bool}:
  +RF = CgS.Result.funcs(Cg.Cg.compile(ds))
  +RC = CgS.Result.cells(Cg.Cg.compile(ds))
  +e1 = {(%CgFuncs.eq(ds) : {Cr.Cir.exec.with(f, _, Mc.M.input(), CgSt0(CgCells(ds), first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out}; e) :
    {Cr.Cir.exec.with(f, RF, Mc.M.input(), CgSt0(CgCells(ds), first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out}}
  +e2 = {(%CgCells.eq(ds) : {Cr.Cir.exec.with(f, RF, Mc.M.input(), CgSt0(_, first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out}; e1) :
    {Cr.Cir.exec.with(f, RF, Mc.M.input(), CgSt0(RC, first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out}}
  +e3 = {(%Equal.sym(Cr.Cir.State, I.St0(Mc.Mach.regs(), RC, first, k, pg, lim, i), CgSt0(RC, first, k, pg, lim, i), CgSt0.eq(RC, first, k, pg, lim, i)) :
      {Cr.Cir.exec.with(f, RF, Mc.M.input(), _) == Cr.Cir.Out.next{st} : Cr.Cir.Out}; e2) :
    {Cr.Cir.exec.with(f, RF, Mc.M.input(), I.St0(Mc.Mach.regs(), RC, first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out}}
  Img.cg.input.mem(p, ds, i, m, k, len, pg, lim, first, n, rd, small, cg.start.unf(ds, i, m, k, len, pg, lim, first, s), f, st, e3)

# =============================================================================
# 3. Basic Nat / Bool / CSteps / Eval / TermBound / Eval.stuck Proofs
# =============================================================================

def cg.mb.u32.is(r: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, SB.U32.eq(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

def cg.nat.bang(-P: Nat -> Type, n: Nat, f: @+x: Nat -> P(x)) -> P(n):
  match n:
    case 0n:
      f(0n)
    case 1n+p:
      cg.nat.bang(x => (@+y: Nat -> P(y)) -> P(1n+x), p, x => f1 => f1(1n+x))(f)

def cg.bool.bang(-P: Bool -> Type, b: Bool, f: @+x: Bool -> P(x)) -> P(b):
  match b:
    case False{}:
      f(False{})
    case True{}:
      f(True{})

def cg.word.bang(+k: Nat, -P: Word(k) -> Type, w: Word(k), f: @+x: Word(k) -> P(x)) -> P(w):
  match k:
    case 0n:
      match w:
        case WNil{}:
          f(WNil{})
    case 1n+p:
      match w:
        case WCon{b, r}:
          cg.bool.bang(b1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r}), b, b1 => f1 =>
            cg.word.bang(p, r1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r1}), r, r1 => f2 => f2(WCon{b1, r1}))(f1))(f)

def cg.name.bang(-P: List<&2, Word(8n)> -> Type, xs: List<&2, Word(8n)>, f: @+y: List<&2, Word(8n)> -> P(y)) -> P(xs):
  match xs:
    case Nil{}:
      f(Nil{})
    case Con{x, r}:
      cg.word.bang(8n, x1 => (@+y: List<&2, Word(8n)> -> P(y)) -> P(Con{x1, r}), x, x1 => f1 =>
        cg.name.bang(r1 => (@+y: List<&2, Word(8n)> -> P(y)) -> P(Con{x1, r1}), r, r1 => f2 => f2(Con{x1, r1}))(f1))(f)

def cg.names.bang(-P: List<&2, List<&2, Word(8n)>> -> Type, xs: List<&2, List<&2, Word(8n)>>,
  f: @+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(xs):
  match xs:
    case Nil{}:
      f(Nil{})
    case Con{x, r}:
      cg.name.bang(x1 => (@+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(Con{x1, r}), x, x1 => f1 =>
        cg.names.bang(r1 => (@+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(Con{x1, r1}), r, r1 => f2 => f2(Con{x1, r1}))(f1))(f)

def cg.quan.bang(-P: Bk.Quan -> Type, q: Bk.Quan, f: @+y: Bk.Quan -> P(y)) -> P(q):
  match q:
    case Bk.Quan.Q0{}:
      f(Bk.Quan.Q0{})
    case Bk.Quan.Q1{}:
      f(Bk.Quan.Q1{})
    case Bk.Quan.Q2{}:
      f(Bk.Quan.Q2{})

def cg.term.bang(-P: Bk.Term -> Type, t: Bk.Term, f: @+y: Bk.Term -> P(y)) -> P(t):
  match t:
    case Bk.Term.Var{i}:
      cg.nat.bang(i1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Var{i1}), i, i1 => f1 => f1(Bk.Term.Var{i1}))(f)
    case Bk.Term.Ref{k}:
      cg.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ref{k1}), k, k1 => f1 => f1(Bk.Term.Ref{k1}))(f)
    case Bk.Term.Ann{a, b}:
      cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ann{a1, b}), a, a1 => f1 =>
        cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ann{a1, b1}), b, b1 => f2 => f2(Bk.Term.Ann{a1, b1}))(f1))(f)
    case Bk.Term.Let{q, a, b}:
      cg.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a, b}), q, q1 => f1 =>
        cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a1, b}), a, a1 => f2 =>
          cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Let{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Typ{a}:
      cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Typ{a1}), a, a1 => f1 => f1(Bk.Term.Typ{a1}))(f)
    case Bk.Term.Min{a, b}:
      cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Min{a1, b}), a, a1 => f1 =>
        cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Min{a1, b1}), b, b1 => f2 => f2(Bk.Term.Min{a1, b1}))(f1))(f)
    case Bk.Term.All{q, a, b}:
      cg.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a, b}), q, q1 => f1 =>
        cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a1, b}), a, a1 => f2 =>
          cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.All{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Lam{q, a}:
      cg.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lam{q1, a}), q, q1 => f1 =>
        cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lam{q1, a1}), a, a1 => f2 => f2(Bk.Term.Lam{q1, a1}))(f1))(f)
    case Bk.Term.App{q, a, b}:
      cg.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a, b}), q, q1 => f1 =>
        cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a1, b}), a, a1 => f2 =>
          cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.App{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Sig{q, a, b}:
      cg.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a, b}), q, q1 => f1 =>
        cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a1, b}), a, a1 => f2 =>
          cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Sig{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Tup{q, a, b}:
      cg.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a, b}), q, q1 => f1 =>
        cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a1, b}), a, a1 => f2 =>
          cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Tup{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Prj{a}:
      cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Prj{a1}), a, a1 => f1 => f1(Bk.Term.Prj{a1}))(f)
    case Bk.Term.Enu{ks}:
      cg.names.bang(ks1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Enu{ks1}), ks, ks1 => f1 => f1(Bk.Term.Enu{ks1}))(f)
    case Bk.Term.Lab{k}:
      cg.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lab{k1}), k, k1 => f1 => f1(Bk.Term.Lab{k1}))(f)
    case Bk.Term.Mat{k, a, b}:
      cg.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a, b}), k, k1 => f1 =>
        cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a1, b}), a, a1 => f2 =>
          cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Mat{k1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Efq{}:
      f(Bk.Term.Efq{})
    case Bk.Term.Eql{a, b, c}:
      cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b, c}), a, a1 => f1 =>
        cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b1, c}), b, b1 => f2 =>
          cg.term.bang(c1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b1, c1}), c, c1 => f3 => f3(Bk.Term.Eql{a1, b1, c1}))(f2))(f1))(f)
    case Bk.Term.Rfl{}:
      f(Bk.Term.Rfl{})
    case Bk.Term.Rwt{a, b, c}:
      cg.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b, c}), a, a1 => f1 =>
        cg.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b1, c}), b, b1 => f2 =>
          cg.term.bang(c1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b1, c1}), c, c1 => f3 => f3(Bk.Term.Rwt{a1, b1, c1}))(f2))(f1))(f)

def cg.fk.bang(-P: A.FK -> Type, k: A.FK, f: @+y: A.FK -> P(y)) -> P(k):
  match k:
    case A.FK.arg{}:
      f(A.FK.arg{})
    case A.FK.val{}:
      f(A.FK.val{})
    case A.FK.fun{}:
      f(A.FK.fun{})
    case A.FK.let{}:
      f(A.FK.let{})
    case A.FK.tupb{}:
      f(A.FK.tupb{})
    case A.FK.tupa{}:
      f(A.FK.tupa{})
    case A.FK.rwt{}:
      f(A.FK.rwt{})
    case A.FK.minb{}:
      f(A.FK.minb{})
    case A.FK.mina{}:
      f(A.FK.mina{})

def cg.af.bang(-P: A.AF -> Type, fr: A.AF, f: @+y: A.AF -> P(y)) -> P(fr):
  match fr:
    case A.AF{k, q, kn, a, b}:
      cg.fk.bang(k1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q, kn, a, b}), k, k1 => f1 =>
        cg.quan.bang(q1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q1, kn, a, b}), q, q1 => f2 =>
          cg.bool.bang(kn1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q1, kn1, a, b}), kn, kn1 => f3 =>
            cg.term.bang(a1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q1, kn1, a1, b}), a, a1 => f4 =>
              cg.term.bang(b1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q1, kn1, a1, b1}), b, b1 => f5 => f5(A.AF{k1, q1, kn1, a1, b1}))(f4))(f3))(f2))(f1))(f)

def cg.afs.bang(-P: List<&2, A.AF> -> Type, fs: List<&2, A.AF>, f: @+y: List<&2, A.AF> -> P(y)) -> P(fs):
  match fs:
    case Nil{}:
      f(Nil{})
    case Con{fr, r}:
      cg.af.bang(fr1 => (@+y: List<&2, A.AF> -> P(y)) -> P(Con{fr1, r}), fr, fr1 => f1 =>
        cg.afs.bang(r1 => (@+y: List<&2, A.AF> -> P(y)) -> P(Con{fr1, r1}), r, r1 => f2 => f2(Con{fr1, r1}))(f1))(f)

def cg.as.bang(-P: A.AS -> Type, s: A.AS, f: @+y: A.AS -> P(y)) -> P(s):
  match s:
    case A.AS{ret, t, fs}:
      cg.bool.bang(r1 => (@+y: A.AS -> P(y)) -> P(A.AS{r1, t, fs}), ret, r1 => f1 =>
        cg.term.bang(t1 => (@+y: A.AS -> P(y)) -> P(A.AS{r1, t1, fs}), t, t1 => f2 =>
          cg.afs.bang(fs1 => (@+y: A.AS -> P(y)) -> P(A.AS{r1, t1, fs1}), fs, fs1 => f3 => f3(A.AS{r1, t1, fs1}))(f2))(f1))(f)

def cg.eq.bang(-A: Type, -a: A, -b: A, -P: Type, e: {a == b : A}) -> (@+e2: {a == b : A} -> P) -> P:
  %e : (@+e2: {a == _ : A} -> P) -> P
  f => f({==})

def cg.lt0(a: Nat, h: {Nat.is_lt(a, 0n) == True{} : Bool}) -> Empty:
  match a:
    case 0n:
      K.bool.ff(Empty, h)
    case 1n+_:
      K.bool.ff(Empty, h)

def cg.lt.step(a: Nat, b: Nat, c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n _:
      K.bool.ff({Nat.is_lt(0n, c) == True{} : Bool}, h1)
    case 0n 1n+q 0n:
      Empty.absurd({False{} == True{} : Bool}, cg.lt0(q, h2))
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+p 0n _:
      K.bool.ff({Nat.is_lt(1n+p, c) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      Empty.absurd({Nat.is_lt(1n+p, 0n) == True{} : Bool}, cg.lt0(q, h2))
    case 1n+p 1n+q 1n+r:
      cg.lt.step(p, q, r, h1, h2)

def cg.lt.succ(a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      cg.lt.succ(p)

def cg.le.trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+_:
      {==}
    case 1n+p 0n _:
      K.bool.ff({Nat.is_le(1n+p, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n:
      K.bool.ff({False{} == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      cg.le.trans(p, q, r, h1, h2)

def cg.le.add(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case 1n+p:
      cg.le.add(p, b)

def cg.lt.abs(a: Nat, b: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_le(b, a) == True{} : Bool}) -> Empty:
  match a b:
    case 0n 0n:
      K.bool.ff(Empty, h1)
    case 0n 1n+_:
      K.bool.ff(Empty, h2)
    case 1n+_ 0n:
      K.bool.ff(Empty, h1)
    case 1n+p 1n+q:
      cg.lt.abs(p, q, h1, h2)

def cg.max.le(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, c) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      h2
    case 1n+_ 0n _:
      h1
    case 1n+_ 1n+_ 0n:
      K.bool.ff({False{} == True{} : Bool}, h1)
    case 1n+p 1n+q 1n+r:
      cg.max.le(p, q, r, h1, h2)

def cg.sub.add(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.bool.ff({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, Nat.sub(q, p)), q, cg.sub.add(p, q, h))

def cg.le.succ(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      cg.le.succ(p)

def cg.sub.le(sm: Nat, kk: Nat, q: Nat, hle: {Nat.is_le(1n+sm, kk) == True{} : Bool}, hk: {Nat.is_le(kk, 1n+q) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(kk, 1n+sm), q) == True{} : Bool}:
  match sm kk q:
    case _ 0n _:
      K.bool.ff({Nat.is_le(0n, q) == True{} : Bool}, hle)
    case 0n 1n+0n _:
      hk
    case 0n 1n+(1n+_) _:
      hk
    case 1n+(+p) 1n+(+r) 0n:
      K.bool.ff({Nat.is_le(Nat.sub(r, 1n+p), 0n) == True{} : Bool}, cg.le.trans(1n+p, r, 0n, hle, hk))
    case 1n+(+p) 1n+(+r) 1n+(+s):
      cg.le.trans(Nat.sub(r, 1n+p), s, 1n+s, cg.sub.le(p, r, s, hle, hk), cg.le.succ(s))

def cg.add.assoc(a: Nat, b: Nat, c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), cg.add.assoc(p, b, c))

def cg.mb.is(x: Maybe<&2, List<&2, Word(8n)>>) -> Type:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

def cg.mb.ne(-a: List<&2, Word(8n)>, e: {None{} == Some{a} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, None{}, Some{a}, e) : cg.mb.is(_)
  Unit{}

def cg.mb.get(x: Maybe<&2, List<&2, Word(8n)>>, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case None{}:
      d
    case Some{a}:
      a

def cg.mb.inj(+a: List<&2, Word(8n)>, -b: List<&2, Word(8n)>, e: {Some{a} == Some{b} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {a == b : List<&2, Word(8n)>}:
  Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, x => cg.mb.get(x, a), Some{a}, Some{b}, e)

def cg.tm.is_t(x: Maybe<Bk.Term>) -> Type:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

def cg.tm.ne(-a: Bk.Term, e: {None{} == Some{a} : Maybe<Bk.Term>}) -> Empty:
  %Equal.sym(Maybe<Bk.Term>, None{}, Some{a}, e) : cg.tm.is_t(_)
  Unit{}

def cg.tm.get(x: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match x:
    case None{}:
      d
    case Some{a}:
      a

def cg.tm.inj(+a: Bk.Term, -b: Bk.Term, e: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, x => cg.tm.get(x, a), Some{a}, Some{b}, e)

def cg.tm.is(r: Maybe<Bk.Term>, +t: Bk.Term, h: {C.Tm.is(r, t) == True{} : Bool}) -> {r == Some{t} : Maybe<Bk.Term>}:
  match r:
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<Bk.Term>}, h)
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))

# Canonical steps helpers
def cg.cs.none(n: Nat, +ds: List<&2, Bk.Def>) -> {C.CSteps(n, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cg.cs.add(a: Nat, +b: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) ->
  {C.CSteps(Nat.add(a, b), ds, r) == C.CSteps(b, ds, C.CSteps(a, ds, r)) : Maybe<Bk.Term>}:
  match a r:
    case 0n _:
      {==}
    case 1n+_ None{}:
      Equal.sym(Maybe<Bk.Term>, C.CSteps(b, ds, None{}), None{}, cg.cs.none(b, ds))
    case 1n+p Some{t}:
      cg.cs.add(p, b, ds, C.CStep(ds, t))

def cg.cs.none_ge(d: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, cn: {C.CStep(ds, u) == None{} : Maybe<Bk.Term>}) ->
  {C.CSteps(1n+d, ds, Some{u}) == None{} : Maybe<Bk.Term>}:
  Equal.trans(Maybe<Bk.Term>, C.CSteps(d, ds, C.CStep(ds, u)), C.CSteps(d, ds, None{}), None{},
    Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(d, ds, z), C.CStep(ds, u), None{}, cn),
    cg.cs.none(d, ds))

def cg.cs.eval(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat) ->
  {Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})) ==
    Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) : Maybe<&2, List<&2, Word(8n)>>}:
  +t = Pg.Program.start(i)
  +e0 = C.term.is_eq_ok(C.Canon.term(t, 0n), t, C.canon.start(i))
  +e1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(n, ds, Some{t}), C.CSteps(n, ds, Some{C.Canon.term(t, 0n)}),
    C.Canon.opt(El.Eval.steps(n, ds, t)),
    Equal.cong(Bk.Term, Maybe<Bk.Term>, z => C.CSteps(n, ds, Some{z}), t, C.Canon.term(t, 0n),
      Equal.sym(Bk.Term, C.Canon.term(t, 0n), t, e0)),
    C.canon.steps(n, ds, t))
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(n, ds, Some{t})),
    Pg.Program.result(ds, C.Canon.opt(El.Eval.steps(n, ds, t))),
    Pg.Program.result(ds, El.Eval.steps(n, ds, t)),
    Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z),
      C.CSteps(n, ds, Some{t}), C.Canon.opt(El.Eval.steps(n, ds, t)), e1),
    C.canon.result(ds, El.Eval.steps(n, ds, t)))

# Program.result(ds, CSteps(n, ds, Some{t})) == Program.result(ds, Eval.steps(n, ds, t)) for ANY t
def cg.cs.res_eq(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  {Pg.Program.result(ds, C.CSteps(n, ds, Some{t})) ==
    Pg.Program.result(ds, El.Eval.steps(n, ds, t)) : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +e1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(p, ds, C.CStep(ds, t)),
        C.CSteps(p, ds, C.CStep(ds, C.Canon.term(t, 0n))),
        C.Canon.opt(El.Eval.steps(1n+p, ds, t)),
        Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(p, ds, z), C.CStep(ds, t), C.CStep(ds, C.Canon.term(t, 0n)),
          Equal.sym(Maybe<Bk.Term>, C.CStep(ds, C.Canon.term(t, 0n)), C.CStep(ds, t), C.canon.step(ds, t))),
        C.canon.steps(1n+p, ds, t))
      Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(1n+p, ds, Some{t})),
        Pg.Program.result(ds, C.Canon.opt(El.Eval.steps(1n+p, ds, t))),
        Pg.Program.result(ds, El.Eval.steps(1n+p, ds, t)),
        Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z),
          C.CSteps(1n+p, ds, Some{t}), C.Canon.opt(El.Eval.steps(1n+p, ds, t)), e1),
        C.canon.result(ds, El.Eval.steps(1n+p, ds, t)))

def cg.res.vals.if(ok: Bool, +v: Bk.Term, +o: List<&2, Word(8n)>,
  e: {Pg.Program.result.if(ok, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, cg.mb.ne(o, e))

def cg.res.vals(+ds: List<&2, Bk.Def>, +v: Bk.Term, +o: List<&2, Word(8n)>,
  e: {Pg.Program.result(ds, Some{v}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  cg.res.vals.if(El.Eval.vals(ds, v, False{}), v, o, e)

def cg.res.some(+ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +o: List<&2, Word(8n)>,
  e: {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &v:Bk.Term -> {r == Some{v} : Maybe<Bk.Term>} & {El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  match r:
    case None{}:
      Empty.absurd(&v:Bk.Term -> {None{} == Some{v} : Maybe<Bk.Term>} & {El.Eval.vals(ds, v, False{}) == True{} : Bool},
        cg.mb.ne(o, e))
    case Some{+v}:
      (v, ({==}, cg.res.vals(ds, v, o, e)))

def cg.res.stops(+ds: List<&2, Bk.Def>, +v: Bk.Term, +o: List<&2, Word(8n)>,
  e: {Pg.Program.result(ds, Some{v}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {C.CStep(ds, v) == None{} : Maybe<Bk.Term>}:
  Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.Canon.opt(z), El.Eval.step(ds, v), None{},
    Me.eval.stops(ds, v, cg.res.vals(ds, v, o, e)))

def cg.nat.cmp3(a: Nat, b: Nat, -G: Type,
  on_lt: @+d: Nat -> @+e: {Nat.add(a, 1n+d) == b : Nat} -> G,
  on_eq: @+e: {a == b : Nat} -> G,
  on_gt: @+d: Nat -> @+e: {Nat.add(b, 1n+d) == a : Nat} -> G) -> G:
  match a b:
    case 0n 0n:
      on_eq({==})
    case 0n 1n+(+q):
      on_lt(q, {==})
    case 1n+(+p) 0n:
      on_gt(p, {==})
    case 1n+(+p) 1n+(+q):
      cg.nat.cmp3(p, q, G,
        +d => +e => on_lt(d, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+d), q, e)),
        +e => on_eq(Equal.cong(Nat, Nat, z => 1n+z, p, q, e)),
        +d => +e => on_gt(d, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, 1n+d), p, e)))

def cg.cs.le_of_step.gt.of(+m: Nat, +k: Nat, +d: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term,
  +es: {C.CSteps(1n+m, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>},
  +ed: {Nat.add(k, 1n+d) == 1n+m : Nat},
  rv: &v:Bk.Term -> {C.CSteps(k, ds, Some{t}) == Some{v} : Maybe<Bk.Term>} & {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> Empty:
  match rv:
    case Tuple{+v, Tuple{+ev, +hv}}:
      +cn = Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.Canon.opt(z), El.Eval.step(ds, v), None{}, Me.eval.stops(ds, v, hv))
      +h1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(1n+m, ds, Some{t}), C.CSteps(Nat.add(k, 1n+d), ds, Some{t}), None{},
        Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), 1n+m, Nat.add(k, 1n+d), Equal.sym(Nat, Nat.add(k, 1n+d), 1n+m, ed)),
        Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(k, 1n+d), ds, Some{t}), C.CSteps(1n+d, ds, C.CSteps(k, ds, Some{t})), None{},
          cg.cs.add(k, 1n+d, ds, Some{t}),
          Equal.trans(Maybe<Bk.Term>, C.CSteps(1n+d, ds, C.CSteps(k, ds, Some{t})), C.CSteps(1n+d, ds, Some{v}), None{},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(1n+d, ds, z), C.CSteps(k, ds, Some{t}), Some{v}, ev),
            cg.cs.none_ge(d, ds, v, cn))))
      cg.tm.ne(t2, Equal.trans(Maybe<Bk.Term>, None{}, C.CSteps(1n+m, ds, Some{t}), Some{t2},
        Equal.sym(Maybe<Bk.Term>, C.CSteps(1n+m, ds, Some{t}), None{}, h1), es))

def cg.cs.le_of_step.gt(+m: Nat, +k: Nat, +d: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +o: List<&2, Word(8n)>,
  +es: {C.CSteps(1n+m, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>},
  +e: {Pg.Program.result(ds, C.CSteps(k, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +ed: {Nat.add(k, 1n+d) == 1n+m : Nat}) -> Empty:
  cg.cs.le_of_step.gt.of(m, k, d, ds, t, t2, es, ed, cg.res.some(ds, C.CSteps(k, ds, Some{t}), o, e))

def cg.cs.le_of_step(+m: Nat, +k: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +o: List<&2, Word(8n)>,
  +es: {C.CSteps(1n+m, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>},
  +e: {Pg.Program.result(ds, C.CSteps(k, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Nat.is_le(1n+m, k) == True{} : Bool}:
  cg.nat.cmp3(1n+m, k, {Nat.is_le(1n+m, k) == True{} : Bool},
    +d => +eq => (%eq : {Nat.is_le(1n+m, _) == True{} : Bool}; cg.le.add(1n+m, 1n+d)),
    +eq => (%eq : {Nat.is_le(1n+m, _) == True{} : Bool}; LgP.lg.le_refl(1n+m)),
    +d => +eq => Empty.absurd({Nat.is_le(1n+m, k) == True{} : Bool}, cg.cs.le_of_step.gt(m, k, d, ds, t, t2, o, es, e, eq)))

def cg.cs.halt_eq.gt(+m: Nat, +k: Nat, +d: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +o: List<&2, Word(8n)>,
  +em: {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>},
  +eq: {Nat.add(k, 1n+d) == m : Nat},
  rv: &v:Bk.Term -> {C.CSteps(k, ds, Some{t}) == Some{v} : Maybe<Bk.Term>} & {El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match rv:
    case Tuple{+v, Tuple{+ev, +hv}}:
      +cnv = Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.Canon.opt(z), El.Eval.step(ds, v), None{}, Me.eval.stops(ds, v, hv))
      +h1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), C.CSteps(Nat.add(k, 1n+d), ds, Some{t}), None{},
        Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), m, Nat.add(k, 1n+d), Equal.sym(Nat, Nat.add(k, 1n+d), m, eq)),
        Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(k, 1n+d), ds, Some{t}), C.CSteps(1n+d, ds, C.CSteps(k, ds, Some{t})), None{},
          cg.cs.add(k, 1n+d, ds, Some{t}),
          Equal.trans(Maybe<Bk.Term>, C.CSteps(1n+d, ds, C.CSteps(k, ds, Some{t})), C.CSteps(1n+d, ds, Some{v}), None{},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(1n+d, ds, z), C.CSteps(k, ds, Some{t}), Some{v}, ev),
            cg.cs.none_ge(d, ds, v, cnv))))
      Empty.absurd({Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
        cg.tm.ne(u, Equal.trans(Maybe<Bk.Term>, None{}, C.CSteps(m, ds, Some{t}), Some{u},
          Equal.sym(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), None{}, h1), em)))

def cg.cs.halt_eq(+m: Nat, +k: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +o: List<&2, Word(8n)>,
  +em: {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>},
  +cn: {C.CStep(ds, u) == None{} : Maybe<Bk.Term>},
  +e: {Pg.Program.result(ds, C.CSteps(k, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  cg.nat.cmp3(m, k, {Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
    +d => +eq => (
      +h1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(k, ds, Some{t}), C.CSteps(Nat.add(m, 1n+d), ds, Some{t}), None{},
        Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), k, Nat.add(m, 1n+d), Equal.sym(Nat, Nat.add(m, 1n+d), k, eq)),
        Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(m, 1n+d), ds, Some{t}), C.CSteps(1n+d, ds, C.CSteps(m, ds, Some{t})), None{},
          cg.cs.add(m, 1n+d, ds, Some{t}),
          Equal.trans(Maybe<Bk.Term>, C.CSteps(1n+d, ds, C.CSteps(m, ds, Some{t})), C.CSteps(1n+d, ds, Some{u}), None{},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(1n+d, ds, z), C.CSteps(m, ds, Some{t}), Some{u}, em),
            cg.cs.none_ge(d, ds, u, cn))))
      Empty.absurd({Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
        cg.mb.ne(o, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.result(ds, C.CSteps(k, ds, Some{t})), Some{o},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(k, ds, Some{t})), None{},
            Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z), C.CSteps(k, ds, Some{t}), None{}, h1)), e)))),
    +eq => (
      +h1 = Equal.trans(Maybe<Bk.Term>, Some{u}, C.CSteps(m, ds, Some{t}), C.CSteps(k, ds, Some{t}),
        Equal.sym(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), Some{u}, em),
        Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), m, k, eq))
      Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Some{u}), Pg.Program.result(ds, C.CSteps(k, ds, Some{t})), Some{o},
        Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z), Some{u}, C.CSteps(k, ds, Some{t}), h1), e)),
    +d => +eq => cg.cs.halt_eq.gt(m, k, d, ds, t, u, o, em, eq, cg.res.some(ds, C.CSteps(k, ds, Some{t}), o, e)))

# Eval.run on None is None
def cg.eval.run_none(n: Nat, +ds: List<&2, Bk.Def>) -> {El.Eval.run(n, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cg.eval.none_ge(d: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, en: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(1n+d, ds, u) == None{} : Maybe<Bk.Term>}:
  Equal.trans(Maybe<Bk.Term>, El.Eval.run(d, ds, El.Eval.step(ds, u)), El.Eval.run(d, ds, None{}), None{},
    Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => El.Eval.run(d, ds, z), El.Eval.step(ds, u), None{}, en),
    cg.eval.run_none(d, ds))

# Eval.stuck contradicts reaching a Program.result via CSteps
def cg.stuck.abs(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +k: Nat, +u: Bk.Term, +v: Bk.Term,
  +ek: {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>},
  +hf: {El.Eval.vals(ds, u, False{}) == False{} : Bool},
  +hn: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>},
  +en: {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> Empty:
  cg.nat.cmp3(k, n, Empty,
    +d => +eq => (
      +h1 = Equal.trans(Maybe<Bk.Term>, El.Eval.steps(n, ds, t), El.Eval.steps(Nat.add(k, 1n+d), ds, t), None{},
        Equal.cong(Nat, Maybe<Bk.Term>, z => El.Eval.steps(z, ds, t), n, Nat.add(k, 1n+d), Equal.sym(Nat, Nat.add(k, 1n+d), n, eq)),
        Equal.trans(Maybe<Bk.Term>, El.Eval.steps(Nat.add(k, 1n+d), ds, t), El.Eval.steps(1n+d, ds, u), None{},
          MeI.mb.steps.split(k, 1n+d, ds, t, u, ek), cg.eval.none_ge(d, ds, u, hn)))
      cg.tm.ne(v, Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.steps(n, ds, t), Some{v},
        Equal.sym(Maybe<Bk.Term>, El.Eval.steps(n, ds, t), None{}, h1), en))),
    +eq => (
      +eu = Equal.trans(Maybe<Bk.Term>, Some{u}, El.Eval.steps(k, ds, t), Some{v},
        Equal.sym(Maybe<Bk.Term>, El.Eval.steps(k, ds, t), Some{u}, ek),
        Equal.trans(Maybe<Bk.Term>, El.Eval.steps(k, ds, t), El.Eval.steps(n, ds, t), Some{v},
          Equal.cong(Nat, Maybe<Bk.Term>, z => El.Eval.steps(z, ds, t), k, n, eq), en))
      +euv = cg.tm.inj(u, v, eu)
      K.bool.ff(Empty, Equal.trans(Bool, False{}, El.Eval.vals(ds, u, False{}), True{},
        Equal.sym(Bool, El.Eval.vals(ds, u, False{}), False{}, hf),
        Equal.trans(Bool, El.Eval.vals(ds, u, False{}), El.Eval.vals(ds, v, False{}), True{},
          Equal.cong(Bk.Term, Bool, z => El.Eval.vals(ds, z, False{}), u, v, euv), hv)))),
    +d => +eq => (
      +hvn = Me.eval.stops(ds, v, hv)
      +h1 = Equal.trans(Maybe<Bk.Term>, El.Eval.steps(k, ds, t), El.Eval.steps(Nat.add(n, 1n+d), ds, t), None{},
        Equal.cong(Nat, Maybe<Bk.Term>, z => El.Eval.steps(z, ds, t), k, Nat.add(n, 1n+d), Equal.sym(Nat, Nat.add(n, 1n+d), k, eq)),
        Equal.trans(Maybe<Bk.Term>, El.Eval.steps(Nat.add(n, 1n+d), ds, t), El.Eval.steps(1n+d, ds, v), None{},
          MeI.mb.steps.split(n, 1n+d, ds, t, v, en), cg.eval.none_ge(d, ds, v, hvn)))
      cg.tm.ne(u, Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.steps(k, ds, t), Some{u},
        Equal.sym(Maybe<Bk.Term>, El.Eval.steps(k, ds, t), None{}, h1), ek))))

def cg.stuck.no_result.v(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +k: Nat, +u: Bk.Term,
  +ek: {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>},
  +hf: {El.Eval.vals(ds, u, False{}) == False{} : Bool},
  +hn: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>},
  rv: &v:Bk.Term -> {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} & {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> Empty:
  match rv:
    case Tuple{+v, Tuple{+ev, +hv}}:
      cg.stuck.abs(ds, t, n, k, u, v, ek, hf, hn, ev, hv)

def cg.stuck.no_result.go(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +bs: List<&2, Word(8n)>, +k: Nat, +u: Bk.Term,
  +en: {Pg.Program.result(ds, C.CSteps(n, ds, Some{t})) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>},
  +ek: {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>},
  +hf: {El.Eval.vals(ds, u, False{}) == False{} : Bool},
  +hn: {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty:
  +ee = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, El.Eval.steps(n, ds, t)),
    Pg.Program.result(ds, C.CSteps(n, ds, Some{t})), Some{bs},
    Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(n, ds, Some{t})),
      Pg.Program.result(ds, El.Eval.steps(n, ds, t)), cg.cs.res_eq(n, ds, t)), en)
  cg.stuck.no_result.v(ds, t, n, k, u, ek, hf, hn, cg.res.some(ds, El.Eval.steps(n, ds, t), bs, ee))

def cg.stuck.no_result.u(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +bs: List<&2, Word(8n)>, +k: Nat, +u: Bk.Term,
  +en: {Pg.Program.result(ds, C.CSteps(n, ds, Some{t})) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>},
  p3: {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
    {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty:
  match p3:
    case Tuple{ek, Tuple{hf, hn}}:
      cg.eq.bang(Maybe<Bk.Term>, El.Eval.steps(k, ds, t), Some{u}, Empty, ek)(+ek1 =>
        cg.eq.bang(Bool, El.Eval.vals(ds, u, False{}), False{}, Empty, hf)(+hf1 =>
          cg.eq.bang(Maybe<Bk.Term>, El.Eval.step(ds, u), None{}, Empty, hn)(+hn1 =>
            cg.stuck.no_result.go(ds, t, n, bs, k, u, en, ek1, hf1, hn1))))

def cg.stuck.no_result.k(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +bs: List<&2, Word(8n)>, +k: Nat,
  +en: {Pg.Program.result(ds, C.CSteps(n, ds, Some{t})) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>},
  p1: &u:Bk.Term -> {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
    {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty:
  match p1:
    case Tuple{u1, p2}:
      cg.term.bang(u => ({El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
        {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty,
        u1, +u => p3 => cg.stuck.no_result.u(ds, t, n, bs, k, u, en, p3))(p2)

def cg.stuck.no_result(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +bs: List<&2, Word(8n)>,
  st: SS.Eval.stuck(ds, t),
  +en: {Pg.Program.result(ds, C.CSteps(n, ds, Some{t})) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  match st:
    case Tuple{k0, p0}:
      cg.nat.bang(k => (&u:Bk.Term -> {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
        {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty,
        k0, +k => p1 => cg.stuck.no_result.k(ds, t, n, bs, k, en, p1))(p0)

# Proving SS.TermBound(ds, t, Bound.fin{kk, Program.largest(p, i, n), cap})
def cg.canon.step_some.of(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u1: Bk.Term,
  w: &t1:Bk.Term -> {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>} &
    {C.Canon.term(u1, 0n) == C.Canon.term(t1, 0n) : Bk.Term}) ->
  &t1:Bk.Term -> {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>} &
    {C.Canon.term(t1, 0n) == C.Canon.term(u1, 0n) : Bk.Term}:
  match w:
    case Tuple{+t1, Tuple{+et1, +ec1}}:
      (t1, (et1, Equal.sym(Bk.Term, C.Canon.term(u1, 0n), C.Canon.term(t1, 0n), ec1)))

def cg.canon.step_some(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +u1: Bk.Term,
  ec: {C.Canon.term(t, 0n) == C.Canon.term(u, 0n) : Bk.Term},
  esu: {El.Eval.step(ds, u) == Some{u1} : Maybe<Bk.Term>}) ->
  &t1:Bk.Term -> {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>} &
    {C.Canon.term(t1, 0n) == C.Canon.term(u1, 0n) : Bk.Term}:
  +e1 = Equal.trans(Maybe<Bk.Term>, C.Canon.opt(El.Eval.step(ds, t)), C.CStep(ds, C.Canon.term(t, 0n)),
    Some{C.Canon.term(u1, 0n)},
    Equal.sym(Maybe<Bk.Term>, C.CStep(ds, C.Canon.term(t, 0n)), C.CStep(ds, t), C.canon.step(ds, t)),
    Equal.trans(Maybe<Bk.Term>, C.CStep(ds, C.Canon.term(t, 0n)), C.CStep(ds, C.Canon.term(u, 0n)),
      Some{C.Canon.term(u1, 0n)},
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => C.CStep(ds, z), C.Canon.term(t, 0n), C.Canon.term(u, 0n), ec),
      Equal.trans(Maybe<Bk.Term>, C.CStep(ds, C.Canon.term(u, 0n)), C.Canon.opt(El.Eval.step(ds, u)),
        Some{C.Canon.term(u1, 0n)},
        C.canon.step(ds, u),
        Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.Canon.opt(z), El.Eval.step(ds, u), Some{u1}, esu))))
  cg.canon.step_some.of(ds, t, u1, MeI.mb.canon_opt_some(El.Eval.step(ds, t), C.Canon.term(u1, 0n), e1))

def cg.canon.size_eq(+t: Bk.Term, +u: Bk.Term, ec: {C.Canon.term(t, 0n) == C.Canon.term(u, 0n) : Bk.Term}) ->
  {Pg.Term.size(t) == Pg.Term.size(u) : Nat}:
  Equal.trans(Nat, Pg.Term.size(t), Pg.Term.size(C.Canon.term(t, 0n)), Pg.Term.size(u),
    Equal.sym(Nat, Pg.Term.size(C.Canon.term(t, 0n)), Pg.Term.size(t), C.canon.size(t, 0n)),
    Equal.trans(Nat, Pg.Term.size(C.Canon.term(t, 0n)), Pg.Term.size(C.Canon.term(u, 0n)), Pg.Term.size(u),
      Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), C.Canon.term(t, 0n), C.Canon.term(u, 0n), ec),
      C.canon.size(u, 0n)))

def cg.canon.vals_eq(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, ec: {C.Canon.term(t, 0n) == C.Canon.term(u, 0n) : Bk.Term}) ->
  {El.Eval.vals(ds, t, False{}) == El.Eval.vals(ds, u, False{}) : Bool}:
  Equal.trans(Bool, El.Eval.vals(ds, t, False{}), El.Eval.vals(ds, C.Canon.term(t, 0n), False{}), El.Eval.vals(ds, u, False{}),
    Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(t, 0n), False{}), El.Eval.vals(ds, t, False{}), C.canon.vals(ds, t, 0n, False{})),
    Equal.trans(Bool, El.Eval.vals(ds, C.Canon.term(t, 0n), False{}), El.Eval.vals(ds, C.Canon.term(u, 0n), False{}), El.Eval.vals(ds, u, False{}),
      Equal.cong(Bk.Term, Bool, z => El.Eval.vals(ds, z, False{}), C.Canon.term(t, 0n), C.Canon.term(u, 0n), ec),
      C.canon.vals(ds, u, 0n, False{})))

def CgPeakBody(+ds: List<&2, Bk.Def>, +p: Nat, +t: Bk.Term, +S: Nat, -uf: Bk.Term) -> Data:
  {SS.Eval.peak(ds, p, t, uf, S) && El.Eval.vals(ds, uf, False{}) == True{} : Bool}

def CgPeak(+ds: List<&2, Bk.Def>, +p: Nat, +t: Bk.Term, +S: Nat) -> Data:
  Sigma<&2, &2, Bk.Term, CgPeakBody(ds, p, t, S)>

def cg.peak.step.wrap(+p: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t1: Bk.Term, +S: Nat,
  +ht_le: {Nat.is_le(Pg.Term.size(t), S) == True{} : Bool},
  +est: {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>},
  w: CgPeak(ds, p, t1, S)
) -> CgPeak(ds, 1n+p, t, S):
  match w:
    case Tuple{+uf, +huf}:
      +hp = K.bool.and_l(SS.Eval.peak(ds, p, t1, uf, S), El.Eval.vals(ds, uf, False{}), huf)
      +hv = K.bool.and_r(SS.Eval.peak(ds, p, t1, uf, S), El.Eval.vals(ds, uf, False{}), huf)
      +hp2 = {(%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t1}, est) :
        {SS.Eval.peak.step(_, t2 => SS.Eval.peak(ds, p, t2, uf, S)) == True{} : Bool}; hp) :
        {SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, uf, S)) == True{} : Bool}}
      (uf, K.bool.and_i(SS.Eval.peak(ds, 1n+p, t, uf, S), El.Eval.vals(ds, uf, False{}),
        K.bool.and_i(Nat.is_le(Pg.Term.size(t), S), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, uf, S)), ht_le, hp2), hv))

def cg.peak.step.some(+p: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +t: Bk.Term, +u1: Bk.Term, +S: Nat, +o: List<&2, Word(8n)>,
  +esu: {El.Eval.step(ds, u) == Some{u1} : Maybe<Bk.Term>},
  +ht_le: {Nat.is_le(Pg.Term.size(t), S) == True{} : Bool},
  +he: {Pg.Program.result(ds, El.Eval.steps(p, ds, u1)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hS: N.Le(Pg.Program.largest.go(1n+p, ds, u), S),
  ih: @+u2:Bk.Term -> @+t2:Bk.Term ->
    @+ec2: {C.Canon.term(t2, 0n) == C.Canon.term(u2, 0n) : Bk.Term} ->
    @+he2: {Pg.Program.result(ds, El.Eval.steps(p, ds, u2)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
    @+hS2: N.Le(Pg.Program.largest.go(p, ds, u2), S) ->
    CgPeak(ds, p, t2, S),
  st1: &t1:Bk.Term -> {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>} &
    {C.Canon.term(t1, 0n) == C.Canon.term(u1, 0n) : Bk.Term}
) -> CgPeak(ds, 1n+p, t, S):
  match st1:
    case Tuple{+t1, Tuple{+est, +ec1}}:
      +hS1 = N.le_trans(Pg.Program.largest.go(p, ds, u1), Pg.Program.largest.go(1n+p, ds, u), S,
        MeI.mb.largest.next(p, ds, u, u1, esu), hS)
      cg.peak.step.wrap(p, ds, t, t1, S, ht_le, est, ih(u1, t1, ec1, he, hS1))

def cg.peak.step(
  r: Maybe<Bk.Term>, p: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +t: Bk.Term, +S: Nat, +o: List<&2, Word(8n)>,
  +ec: {C.Canon.term(t, 0n) == C.Canon.term(u, 0n) : Bk.Term},
  +esu: {El.Eval.step(ds, u) == r : Maybe<Bk.Term>},
  +ht_le: {Nat.is_le(Pg.Term.size(t), S) == True{} : Bool},
  +he: {Pg.Program.result(ds, El.Eval.run(p, ds, r)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hS: N.Le(Pg.Program.largest.go(1n+p, ds, u), S),
  ih: @+u1:Bk.Term -> @+t1:Bk.Term ->
    @+ec1: {C.Canon.term(t1, 0n) == C.Canon.term(u1, 0n) : Bk.Term} ->
    @+he1: {Pg.Program.result(ds, El.Eval.steps(p, ds, u1)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
    @+hS1: N.Le(Pg.Program.largest.go(p, ds, u1), S) ->
    CgPeak(ds, p, t1, S)
) -> CgPeak(ds, 1n+p, t, S):
  match r:
    case None{}:
      +e0 = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.result(ds, El.Eval.run(p, ds, None{})), Some{o},
        Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, El.Eval.run(p, ds, None{})), None{},
          Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z), El.Eval.run(p, ds, None{}), None{}, cg.eval.run_none(p, ds))),
        he)
      Empty.absurd(CgPeak(ds, 1n+p, t, S), cg.mb.ne(o, e0))
    case Some{+u1}:
      cg.peak.step.some(p, ds, u, t, u1, S, o, esu, ht_le, he, hS, ih, cg.canon.step_some(ds, t, u, u1, ec, esu))

def cg.peak.of(
  k: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +t: Bk.Term, +S: Nat, +o: List<&2, Word(8n)>,
  +ec: {C.Canon.term(t, 0n) == C.Canon.term(u, 0n) : Bk.Term},
  +he: {Pg.Program.result(ds, El.Eval.steps(k, ds, u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hS: N.Le(Pg.Program.largest.go(k, ds, u), S)
) -> CgPeak(ds, k, t, S):
  match k:
    case 0n:
      +ht_le = MeI.me.fromT(Nat.is_le(Pg.Term.size(t), S),
        N.le_rw_l(Pg.Term.size(u), Pg.Term.size(t), S,
          Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(u), cg.canon.size_eq(t, u, ec)),
          N.le_trans(Pg.Term.size(u), Pg.Program.largest.go(0n, ds, u), S, MeI.mb.largest.self(0n, ds, u), hS)))
      +hvu = cg.res.vals(ds, u, o, he)
      +hvt = Equal.trans(Bool, El.Eval.vals(ds, t, False{}), El.Eval.vals(ds, u, False{}), True{}, cg.canon.vals_eq(ds, t, u, ec), hvu)
      (t, K.bool.and_i(SS.Eval.peak(ds, 0n, t, t, S), El.Eval.vals(ds, t, False{}),
        K.bool.and_i(Nat.is_le(Pg.Term.size(t), S), C.Term.is_eq(t, t), ht_le, C.term.is_eq_refl(t)), hvt))
    case 1n+(+p):
      +ht_le = MeI.me.fromT(Nat.is_le(Pg.Term.size(t), S),
        N.le_rw_l(Pg.Term.size(u), Pg.Term.size(t), S,
          Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(u), cg.canon.size_eq(t, u, ec)),
          N.le_trans(Pg.Term.size(u), Pg.Program.largest.go(1n+p, ds, u), S, MeI.mb.largest.self(1n+p, ds, u), hS)))
      cg.peak.step(El.Eval.step(ds, u), p, ds, u, t, S, o, ec, {==}, ht_le, he, hS,
        +u1 => +t1 => +ec1 => +he1 => +hS1 => cg.peak.of(p, ds, u1, t1, S, o, ec1, he1, hS1))

def cg.term_bound.wrap(+ds: List<&2, Bk.Def>, +t: Bk.Term, +kk: Nat, +S: Nat, +cap: Nat,
  w: CgPeak(ds, kk, t, S)
) -> SS.TermBound(ds, t, SS.Bound.fin{kk, S, cap}):
  match w:
    case Tuple{+uf, +huf}:
      +hp = K.bool.and_l(SS.Eval.peak(ds, kk, t, uf, S), El.Eval.vals(ds, uf, False{}), huf)
      +hv = K.bool.and_r(SS.Eval.peak(ds, kk, t, uf, S), El.Eval.vals(ds, uf, False{}), huf)
      (kk, (uf, K.bool.and_i(Nat.is_le(kk, kk) && SS.Eval.peak(ds, kk, t, uf, S), El.Eval.vals(ds, uf, False{}),
        K.bool.and_i(Nat.is_le(kk, kk), SS.Eval.peak(ds, kk, t, uf, S), LgP.lg.le_refl(kk), hp), hv)))

def cg.term_bound.of(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +n: Nat, +jj: Nat, +kk: Nat, +o: List<&2, Word(8n)>, +t: Bk.Term, +cap: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hjk: {Nat.add(jj, kk) == n : Nat},
  w: &u0:Bk.Term -> {El.Eval.steps(jj, ds, Pg.Program.start(i)) == Some{u0} : Maybe<Bk.Term>} & {t == C.Canon.term(u0, 0n) : Bk.Term}
) -> SS.TermBound(ds, t, SS.Bound.fin{kk, Pg.Program.largest(p, i, n), cap}):
  match w:
    case Tuple{+u0, Tuple{+eu0, +et0}}:
      +S = Pg.Program.largest(p, i, n)
      +ec0 = Equal.trans(Bk.Term, C.Canon.term(t, 0n), C.Canon.term(C.Canon.term(u0, 0n), 0n), C.Canon.term(u0, 0n),
        Equal.cong(Bk.Term, Bk.Term, z => C.Canon.term(z, 0n), t, C.Canon.term(u0, 0n), et0),
        C.canon.idem(u0, 0n))
      +he1 = {(%Equal.sym(Nat, Nat.add(jj, kk), n, hjk) :
        {Pg.Program.result(ds, El.Eval.steps(_, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; he) :
        {Pg.Program.result(ds, El.Eval.steps(Nat.add(jj, kk), ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}
      +he_u0 = {(%MeI.mb.steps.split(jj, kk, ds, Pg.Program.start(i), u0, eu0) :
        {Pg.Program.result(ds, _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; he1) :
        {Pg.Program.result(ds, El.Eval.steps(kk, ds, u0)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}
      +hS1 = N.le_rw_r(Pg.Program.largest.go(kk, ds, u0), Pg.Program.largest.go(Nat.add(jj, kk), ds, Pg.Program.start(i)),
        Pg.Program.largest.go(n, ds, Pg.Program.start(i)),
        Equal.cong(Nat, Nat, z => Pg.Program.largest.go(z, ds, Pg.Program.start(i)), Nat.add(jj, kk), n, hjk),
        MeI.mb.largest.rest(jj, kk, ds, Pg.Program.start(i), u0, eu0))
      +hS = N.le_rw_r(Pg.Program.largest.go(kk, ds, u0), Pg.Program.largest.go(n, ds, Pg.Program.start(i)), S,
        Equal.sym(Nat, S, Pg.Program.largest.go(n, ds, Pg.Program.start(i)), MeI.mb.largest.eq(p, ds, i, n, rd)), hS1)
      cg.term_bound.wrap(ds, t, kk, S, cap, cg.peak.of(kk, ds, u0, t, S, o, ec0, he_u0, hS))

def cg.term_bound(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +n: Nat, +jj: Nat, +kk: Nat, +o: List<&2, Word(8n)>, +t: Bk.Term, +cap: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hjk: {Nat.add(jj, kk) == n : Nat},
  +ht: {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), t) == True{} : Bool}
) -> SS.TermBound(ds, t, SS.Bound.fin{kk, Pg.Program.largest(p, i, n), cap}):
  cg.term_bound.of(p, ds, i, n, jj, kk, o, t, cap, rd, he, hjk, MeI.mb.csteps_eval(jj, ds, i, t, ht))

# 2b. Round plumbing: from the VM round law's NextM / HaltM to CgRnd / CgHR
# -------------------------------------------------------------------------

def cg.le.max_r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      cg.le.max_r(0n, q)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cg.le.max_r(p, q)

def cg.le.max_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      LgP.lg.le_refl(1n+p)
    case 1n+p 1n+q:
      cg.le.max_l(p, q)

# Next.memc with Need <= cap gives CgNext.mem
def cg.rnd.mem(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +u: Cr.Cir.State,
  +hnd: {Nat.is_le(Me.Need(Hp.Cx.ds(x), st, s), cap) == True{} : Bool},
  +rm: {Mv.Next.memc(x, st, s, cap, u) == True{} : Bool}) -> {CgNext.mem(st, cap, u) == True{} : Bool}:
  +cs = Me.Mem.cells(st)
  +nd = Me.Need(Hp.Cx.ds(x), st, s)
  +h1 = K.bool.and_l(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), Nat.max(Nat.max(cs, nd), cap)), rm)
  +h2 = K.bool.and_r(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), Nat.max(Nat.max(cs, nd), cap)), rm)
  +hmx0 = cg.max.le(cs, nd, Nat.max(cs, cap), cg.le.max_l(cs, cap),
    cg.le.trans(nd, cap, Nat.max(cs, cap), hnd, cg.le.max_r(cs, cap)))
  +hmx = cg.max.le(Nat.max(cs, nd), cap, Nat.max(cs, cap), hmx0, cg.le.max_r(cs, cap))
  K.bool.and_i(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), Nat.max(cs, cap)), h1,
    cg.le.trans(Me.Mem.cells(u), Nat.max(Nat.max(cs, nd), cap), Nat.max(cs, cap), h2, hmx))

def cg.rnd.or(a: Bool, -b: Bool, +h: {Bool.or(a, b) == True{} : Bool}) -> Or({a == True{} : Bool}, {b == True{} : Bool}):
  match a:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

def cg.rnd.pick.any(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS, +s2: A.AS, +u: Cr.Cir.State, +m: Nat,
  +j2: {CgJ(x, meta, u, s2) == True{} : Bool},
  c: Or({A.AO.adm(s, s2) == True{} : Bool}, {C.Tm.is(C.CSteps(1n+m, Hp.Cx.ds(x), Some{A.AS.term(s)}), A.AS.term(s2)) == True{} : Bool})) ->
  CgRnd.any(x, meta, s, u):
  match c:
    case Inl{+ha}:
      +eq = C.term.is_eq_ok(A.AS.term(s2), A.AS.term(s),
        K.bool.and_l(C.Term.is_eq(A.AS.term(s2), A.AS.term(s)), Nat.is_lt(A.AS.w(s2), A.AS.w(s)), ha))
      Inl{(s2, (j2, (eq, K.bool.and_r(C.Term.is_eq(A.AS.term(s2), A.AS.term(s)), Nat.is_lt(A.AS.w(s2), A.AS.w(s)), ha))))}
    case Inr{+hb}:
      Inr{Inl{(s2, (j2, (m, cg.tm.is(C.CSteps(1n+m, Hp.Cx.ds(x), Some{A.AS.term(s)}), A.AS.term(s2), hb))))}}

def cg.rnd.pick.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +s2: A.AS, +u: Cr.Cir.State, +m: Nat,
  +j2: {CgJ(x, meta, u, s2) == True{} : Bool},
  +rm: {CgNext.mem(st, cap, u) == True{} : Bool},
  c: Or({A.AO.adm(s, s2) == True{} : Bool}, {C.Tm.is(C.CSteps(1n+m, Hp.Cx.ds(x), Some{A.AS.term(s)}), A.AS.term(s2)) == True{} : Bool})) ->
  CgRnd.fin(x, meta, st, s, cap, u):
  match c:
    case Inl{+ha}:
      +eq = C.term.is_eq_ok(A.AS.term(s2), A.AS.term(s),
        K.bool.and_l(C.Term.is_eq(A.AS.term(s2), A.AS.term(s)), Nat.is_lt(A.AS.w(s2), A.AS.w(s)), ha))
      Inl{(s2, (j2, (rm, (eq, K.bool.and_r(C.Term.is_eq(A.AS.term(s2), A.AS.term(s)), Nat.is_lt(A.AS.w(s2), A.AS.w(s)), ha)))))}
    case Inr{+hb}:
      Inr{(s2, (j2, (rm, (m, cg.tm.is(C.CSteps(1n+m, Hp.Cx.ds(x), Some{A.AS.term(s)}), A.AS.term(s2), hb)))))}

# peak gives steps (as sem_expr's se.eval_peak.steps)
def cg.peak.steps.go(m: Maybe<Bk.Term>, +p: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s)) == True{} : Bool},
  rec: @+t2:Bk.Term -> {SS.Eval.peak(ds, p, t2, u, s) == True{} : Bool} -> {El.Eval.steps(p, ds, t2) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(p, ds, m) == Some{u} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      K.bool.ff({El.Eval.run(p, ds, None{}) == Some{u} : Maybe<Bk.Term>}, h)
    case Some{t2}:
      rec(t2, h)

def cg.peak.steps(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak(ds, n, t, u, s) == True{} : Bool}) ->
  {El.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      +eq = C.term.is_eq_ok(t, u, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h))
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, t, u, eq)
    case 1n++p:
      +hs = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s),
        SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h)
      cg.peak.steps.go(El.Eval.step(ds, t), p, ds, u, s, hs, t2 => ht2 => cg.peak.steps(p, ds, t2, u, s, ht2))

# a term that reaches a value is not stuck
def cg.tbs.u(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +v: Bk.Term,
  +ev: {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  +k: Nat, +u: Bk.Term,
  p3: {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
    {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty:
  match p3:
    case Tuple{ek, Tuple{hf, hn}}:
      cg.eq.bang(Maybe<Bk.Term>, El.Eval.steps(k, ds, t), Some{u}, Empty, ek)(+ek1 =>
        cg.eq.bang(Bool, El.Eval.vals(ds, u, False{}), False{}, Empty, hf)(+hf1 =>
          cg.eq.bang(Maybe<Bk.Term>, El.Eval.step(ds, u), None{}, Empty, hn)(+hn1 =>
            cg.stuck.abs(ds, t, n, k, u, v, ek1, hf1, hn1, ev, hv))))

def cg.tbs.k(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +v: Bk.Term,
  +ev: {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  +k: Nat,
  p1: &u:Bk.Term -> {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
    {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty:
  match p1:
    case Tuple{u1, p2}:
      cg.term.bang(u => ({El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
        {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty,
        u1, +u => p3 => cg.tbs.u(ds, t, n, v, ev, hv, k, u, p3))(p2)

def cg.tbs(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +v: Bk.Term,
  +ev: {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  st: Mv.Stuck(ds, t)) -> Empty:
  match st:
    case Tuple{k0, p0}:
      cg.nat.bang(k => (&u:Bk.Term -> {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
        {El.Eval.vals(ds, u, False{}) == False{} : Bool} & {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}) -> Empty,
        k0, +k => p1 => cg.tbs.k(ds, t, n, v, ev, hv, k, p1))(p0)

def cg.tb.stuck.u(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +S: Nat, +k: Nat, +u: Bk.Term,
  +h: {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, S) && El.Eval.vals(ds, u, False{}) == True{} : Bool},
  st: Mv.Stuck(ds, t)) -> Empty:
  +hp = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, S), El.Eval.vals(ds, u, False{}), h)
  +hv = K.bool.and_r(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, S), El.Eval.vals(ds, u, False{}), h)
  +pk = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, u, S), hp)
  cg.tbs(ds, t, k, u, cg.peak.steps(k, ds, t, u, S, pk), hv, st)

def cg.tb.stuck.k(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +S: Nat, +k: Nat,
  p1: &u:Bk.Term -> {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, S) && El.Eval.vals(ds, u, False{}) == True{} : Bool},
  st: Mv.Stuck(ds, t)) -> Empty:
  match p1:
    case Tuple{u1, h1}:
      cg.term.bang(u => {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, S) && El.Eval.vals(ds, u, False{}) == True{} : Bool} ->
        Mv.Stuck(ds, t) -> Empty,
        u1, +u => h => st1 => cg.eq.bang(Bool, Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, S) && El.Eval.vals(ds, u, False{}),
          True{}, Empty, h)(+h2 => cg.tb.stuck.u(ds, t, n, S, k, u, h2, st1)))(h1, st)

# Bound.fin's TermBound (t reaches a value) excludes a stuck t
def cg.tb.stuck(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +S: Nat, +cap: Nat,
  tb: SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}), st: Mv.Stuck(ds, t)) -> Empty:
  match tb:
    case Tuple{k0, p0}:
      cg.nat.bang(k => (&u:Bk.Term -> {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, S) && El.Eval.vals(ds, u, False{}) == True{} : Bool}) ->
        Mv.Stuck(ds, t) -> Empty,
        k0, +k => p1 => st1 => cg.tb.stuck.k(ds, t, n, S, k, p1, st1))(p0, st)

# the post of the per-fuel VM round (Bound.any): a move, or a stuck state
# reached from a stuck term
def cg.NextA(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS) -> Cr.Cir.State -> Type:
  RA.ra.NextA(x, st, s)

# the per-fuel outcome of round_any is CgRoundOut
def cg.safe.of(o: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: RA.ra.Safe(o, Q, H)) -> CgRoundOut(o, Q, H):
  match o:
    case Cr.Cir.Out.next{+u}:
      h
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{+k, +st2}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cg.rnd.next.any.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS,
  +u: Cr.Cir.State, +s2: A.AS, +m: Nat,
  +ok2: {A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}) == True{} : Bool},
  +hm2: {R.MInv(x, u, s2) == True{} : Bool}) -> CgRnd.any(x, meta, s, u):
  +ds = Hp.Cx.ds(x)
  +rel = Bool.or(A.AO.adm(s, s2), C.Tm.is(C.CSteps(1n+m, ds, Some{A.AS.term(s)}), A.AS.term(s2)))
  +hok = K.bool.and_l(A.AS.ok0(ds, s2), rel, ok2)
  +hr = K.bool.and_r(A.AS.ok0(ds, s2), rel, ok2)
  cg.rnd.pick.any(x, meta, s, s2, u, m, K.bool.and_i(R.MInv(x, u, s2), A.AS.ok0(ds, s2), hm2, hok),
    cg.rnd.or(A.AO.adm(s, s2), C.Tm.is(C.CSteps(1n+m, ds, Some{A.AS.term(s)}), A.AS.term(s2)), hr))

def cg.rnd.next.any.p2(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS,
  +u: Cr.Cir.State, +s2: A.AS,
  p2: A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, u, s2) == True{} : Bool}) ->
  CgRnd.any(x, meta, s, u):
  match p2:
    case Tuple{Tuple{m0, ok0}, hm}:
      cg.nat.bang(m => {A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}) == True{} : Bool} ->
        {R.MInv(x, u, s2) == True{} : Bool} -> CgRnd.any(x, meta, s, u),
        m0, m => ok1 => hm1 =>
          cg.eq.bang(Bool, A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}), True{}, CgRnd.any(x, meta, s, u), ok1)(ok2 =>
          cg.eq.bang(Bool, R.MInv(x, u, s2), True{}, CgRnd.any(x, meta, s, u), hm1)(hm2 =>
            cg.rnd.next.any.go(x, meta, s, u, s2, m, ok2, hm2))))(ok0, hm)

def cg.rnd.next.any(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS,
  +u: Cr.Cir.State, h: &s2:A.AS -> A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, u, s2) == True{} : Bool}) ->
  CgRnd.any(x, meta, s, u):
  match h:
    case Tuple{s2_0, p1}:
      cg.as.bang(s2 => (A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, u, s2) == True{} : Bool}) ->
        CgRnd.any(x, meta, s, u), s2_0, s2 => p2 => cg.rnd.next.any.p2(x, meta, s, u, s2, p2))(p1)

def cg.rnd.stuck.any.p2(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS, +u: Cr.Cir.State, +s2: A.AS,
  p2: {R.MInv(x, u, s2) && A.AS.ok0(Hp.Cx.ds(x), s2) == True{} : Bool} & Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s2)) &
    Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s))) ->
  CgRnd.any(x, meta, s, u):
  match p2:
    case Tuple{hm, Tuple{sk2, _}}:
      Inr{Inr{(s2, (hm, sk2))}}

def cg.rnd.stuck.any(+x: Hp.Cx, +meta: Mc.Img.Trie, +s: A.AS, +u: Cr.Cir.State,
  h: &s2:A.AS -> {R.MInv(x, u, s2) && A.AS.ok0(Hp.Cx.ds(x), s2) == True{} : Bool} & Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s2)) &
    Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s))) ->
  CgRnd.any(x, meta, s, u):
  match h:
    case Tuple{s2_0, p1}:
      cg.as.bang(s2 => ({R.MInv(x, u, s2) && A.AS.ok0(Hp.Cx.ds(x), s2) == True{} : Bool} & Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s2)) &
        Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s))) ->
        CgRnd.any(x, meta, s, u), s2_0, +s2 => p2 => cg.rnd.stuck.any.p2(x, meta, s, u, s2, p2))(p1)

def cg.rnd.nexta(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State,
  h: cg.NextA(x, st, s, u)) -> CgRnd.any(x, meta, s, u):
  match h:
    case Inl{a}:
      cg.rnd.next.any(x, meta, s, u, a)
    case Inr{b}:
      cg.rnd.stuck.any(x, meta, s, u, b)

def cg.rnd.next.fin.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat,
  +hnd: {Nat.is_le(Me.Need(Hp.Cx.ds(x), st, s), cap) == True{} : Bool},
  +u: Cr.Cir.State, +s2: A.AS, +m: Nat,
  +ok2: {A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}) == True{} : Bool},
  +hm2: {R.MInv(x, u, s2) && Mv.Next.memc(x, st, s, cap, u) == True{} : Bool}) -> CgRnd.fin(x, meta, st, s, cap, u):
  +ds = Hp.Cx.ds(x)
  +rel = Bool.or(A.AO.adm(s, s2), C.Tm.is(C.CSteps(1n+m, ds, Some{A.AS.term(s)}), A.AS.term(s2)))
  +hok = K.bool.and_l(A.AS.ok0(ds, s2), rel, ok2)
  +hr = K.bool.and_r(A.AS.ok0(ds, s2), rel, ok2)
  +hmi = K.bool.and_l(R.MInv(x, u, s2), Mv.Next.memc(x, st, s, cap, u), hm2)
  +rm = K.bool.and_r(R.MInv(x, u, s2), Mv.Next.memc(x, st, s, cap, u), hm2)
  cg.rnd.pick.fin(x, meta, st, s, cap, s2, u, m, K.bool.and_i(R.MInv(x, u, s2), A.AS.ok0(ds, s2), hmi, hok),
    cg.rnd.mem(x, st, s, cap, u, hnd, rm),
    cg.rnd.or(A.AO.adm(s, s2), C.Tm.is(C.CSteps(1n+m, ds, Some{A.AS.term(s)}), A.AS.term(s2)), hr))

def cg.rnd.next.fin.p2(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat,
  +hnd: {Nat.is_le(Me.Need(Hp.Cx.ds(x), st, s), cap) == True{} : Bool},
  +u: Cr.Cir.State, +s2: A.AS,
  p2: A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, u, s2) && Mv.Next.memc(x, st, s, cap, u) == True{} : Bool}) ->
  CgRnd.fin(x, meta, st, s, cap, u):
  match p2:
    case Tuple{Tuple{m0, ok0}, hm}:
      cg.nat.bang(m => {A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}) == True{} : Bool} ->
        {R.MInv(x, u, s2) && Mv.Next.memc(x, st, s, cap, u) == True{} : Bool} -> CgRnd.fin(x, meta, st, s, cap, u),
        m0, m => ok1 => hm1 =>
          cg.eq.bang(Bool, A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}), True{}, CgRnd.fin(x, meta, st, s, cap, u), ok1)(ok2 =>
          cg.eq.bang(Bool, R.MInv(x, u, s2) && Mv.Next.memc(x, st, s, cap, u), True{}, CgRnd.fin(x, meta, st, s, cap, u), hm1)(hm2 =>
            cg.rnd.next.fin.go(x, meta, st, s, cap, hnd, u, s2, m, ok2, hm2))))(ok0, hm)

def cg.rnd.next.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat,
  +hnd: {Nat.is_le(Me.Need(Hp.Cx.ds(x), st, s), cap) == True{} : Bool},
  +u: Cr.Cir.State,
  h: &s2:A.AS -> A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, u, s2) && Mv.Next.memc(x, st, s, cap, u) == True{} : Bool}) ->
  CgRnd.fin(x, meta, st, s, cap, u):
  match h:
    case Tuple{s2_0, p1}:
      cg.as.bang(s2 => (A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, u, s2) && Mv.Next.memc(x, st, s, cap, u) == True{} : Bool}) ->
        CgRnd.fin(x, meta, st, s, cap, u), s2_0, s2 => p2 => cg.rnd.next.fin.p2(x, meta, st, s, cap, hnd, u, s2, p2))(p1)

def cg.rnd.stuck.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +kk: Nat, +S: Nat,
  tb: SS.TermBound(Hp.Cx.ds(x), A.AS.term(s), SS.Bound.fin{kk, S, cap}), +u: Cr.Cir.State,
  h: &s2:A.AS -> {R.MInv(x, u, s2) && A.AS.ok0(Hp.Cx.ds(x), s2) && Mv.Next.memc(x, st, s, cap, u) == True{} : Bool} &
    Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s2)) & Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s))) ->
  CgRnd.fin(x, meta, st, s, cap, u):
  match h:
    case Tuple{_, p1}:
      match p1:
        case Tuple{_, Tuple{_, sk}}:
          Empty.absurd(CgRnd.fin(x, meta, st, s, cap, u), cg.tb.stuck(Hp.Cx.ds(x), A.AS.term(s), kk, S, cap, tb, sk))

def cg.rnd.nextc.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +kk: Nat, +S: Nat,
  tb: SS.TermBound(Hp.Cx.ds(x), A.AS.term(s), SS.Bound.fin{kk, S, cap}),
  +hnd: {Nat.is_le(Me.Need(Hp.Cx.ds(x), st, s), cap) == True{} : Bool},
  +u: Cr.Cir.State, h: Mv.NextMC(x, st, s, cap, u)) -> CgRnd.fin(x, meta, st, s, cap, u):
  match h:
    case Inl{a}:
      cg.rnd.next.fin(x, meta, st, s, cap, hnd, u, a)
    case Inr{b}:
      cg.rnd.stuck.fin(x, meta, st, s, cap, kk, S, tb, u, b)

def cg.rnd.tm.none(r: Maybe<Bk.Term>, +h: {C.Tm.none(r) == True{} : Bool}) -> {r == None{} : Maybe<Bk.Term>}:
  match r:
    case Some{_}:
      K.bool.ff({r == None{} : Maybe<Bk.Term>}, h)
    case None{}:
      {==}

def cg.rnd.name.ok(a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(a, b) == True{} : Bool}) ->
  {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      +ex = SB.W.eq(8n, x, y, K.bool.and_l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), e))
      +er = cg.rnd.name.ok(xs, ys, K.bool.and_r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), e))
      %ex : {Con{x, xs} == Con{_, ys} : List<&2, Word(8n)>}
      %er : {Con{x, xs} == Con{x, _} : List<&2, Word(8n)>}
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({a == b : List<&2, Word(8n)>}, e)
    case Con{_, _} Nil{}:
      K.bool.ff({a == b : List<&2, Word(8n)>}, e)

def cg.rnd.hr0(r: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Bk.Term, +k: U32, +out: List<&2, Word(8n)>,
  +st2: Cr.Cir.State, +er: {Pg.Program.result(ds, Some{u}) == r : Maybe<&2, List<&2, Word(8n)>>},
  +cn: {C.CStep(ds, u) == None{} : Maybe<Bk.Term>}, +ar: {A.AO.res(k, r, out) == True{} : Bool},
  +hr: {Bool.or(Bool.not(U32.is_eq(k, 0)), Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out)) == True{} : Bool}) ->
  CgHR0(ds, u, k, st2):
  match r:
    case Some{+bs}:
      +e0 = SB.U32.eq(k, 0, K.bool.and_l(U32.is_eq(k, 0), Sd.Name.is_eq(bs, out), ar))
      +eb = cg.rnd.name.ok(bs, out, K.bool.and_r(U32.is_eq(k, 0), Sd.Name.is_eq(bs, out), ar))
      +hn = {(%e0 : {Bool.or(Bool.not(U32.is_eq(_, 0)), Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out)) == True{} : Bool}; hr) :
        {Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out) == True{} : Bool}}
      +eo = cg.rnd.name.ok(List.reverse(&2, Word(8n), Lg.St.out(st2)), out, hn)
      +ex = Equal.trans(List<&2, Word(8n)>, bs, out, List.reverse(&2, Word(8n), Lg.St.out(st2)), eb,
        Equal.sym(List<&2, Word(8n)>, List.reverse(&2, Word(8n), Lg.St.out(st2)), out, eo))
      Inl{(e0, (cn, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Some{u}), Some{bs},
        Some{List.reverse(&2, Word(8n), Lg.St.out(st2))}, er,
        Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, bs, List.reverse(&2, Word(8n), Lg.St.out(st2)), ex))))}
    case None{}:
      Inr{(SB.U32.eq(k, 2, ar), (cn, er))}

def cg.rnd.halt.at(r: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +t: Bk.Term, +m: Nat, +k: U32, +out: List<&2, Word(8n)>, +st2: Cr.Cir.State,
  +er: {C.CSteps(m, ds, Some{t}) == r : Maybe<Bk.Term>},
  +ok: {A.AO.halt_at(ds, k, out, r) == True{} : Bool},
  +hh: {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool}) -> CgHR(ds, t, k, st2):
  match r:
    case None{}:
      K.bool.ff(CgHR(ds, t, k, st2), ok)
    case Some{+u}:
      +ho = Bool.or(Bool.not(U32.is_eq(k, 0)), Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out))
      +rs = A.AO.res(k, Pg.Program.result(ds, Some{u}), out)
      (m, (u, (er, cg.rnd.hr0(Pg.Program.result(ds, Some{u}), ds, u, k, out, st2, {==},
        cg.rnd.tm.none(C.CStep(ds, u), K.bool.and_l(C.Tm.none(C.CStep(ds, u)), rs, ok)),
        K.bool.and_r(C.Tm.none(C.CStep(ds, u)), rs, ok),
        K.bool.and_r(U32.is_eq(k, k), ho, hh)))))

def cg.rnd.halt.p2(+ds: List<&2, Bk.Def>, +s: A.AS, +k: U32, +st2: Cr.Cir.State, +out: List<&2, Word(8n)>,
  p2: A.AO.ok_multi(ds, s, A.AO.halt{k, out}) & {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool}) ->
  CgHR(ds, A.AS.term(s), k, st2):
  match p2:
    case Tuple{Tuple{m0, ok0}, hh}:
      cg.nat.bang(m => {A.AO.ok_at(m, ds, s, A.AO.halt{k, out}) == True{} : Bool} ->
        {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool} -> CgHR(ds, A.AS.term(s), k, st2),
        m0, m => ok1 => hh1 =>
          cg.eq.bang(Bool, A.AO.ok_at(m, ds, s, A.AO.halt{k, out}), True{}, CgHR(ds, A.AS.term(s), k, st2), ok1)(ok2 =>
          cg.eq.bang(Bool, Mv.Halt.is(A.AO.halt{k, out}, k, st2), True{}, CgHR(ds, A.AS.term(s), k, st2), hh1)(hh2 =>
            cg.rnd.halt.at(C.CSteps(m, ds, Some{A.AS.term(s)}), ds, A.AS.term(s), m, k, out, st2, {==}, ok2, hh2))))(ok0, hh)

def cg.rnd.halt(+x: Hp.Cx, +s: A.AS, +k: U32, +st2: Cr.Cir.State, h: Mv.HaltM(x, s, k, st2)) ->
  CgHR(Hp.Cx.ds(x), A.AS.term(s), k, st2):
  match h:
    case Tuple{out0, p1}:
      cg.name.bang(out => (A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.halt{k, out}) & {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool}) ->
        CgHR(Hp.Cx.ds(x), A.AS.term(s), k, st2), out0, out => p2 => cg.rnd.halt.p2(Hp.Cx.ds(x), s, k, st2, out, p2))(p1)

# a Tot.with run seen at any fuel p
def cg.rnd.nd(-o: Cr.Cir.Out, +d: {Lg.Out.done(o) == True{} : Bool}, e: {o == Cr.Cir.Out.not_done{} : Cr.Cir.Out}) -> Empty:
  K.bool.ff(Empty, (%e : {Lg.Out.done(_) == True{} : Bool}; d))

def cg.rnd.out.of(r: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: Or({r == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(r, lim, b, Q, H))) -> CgRoundOut(r, Q, H):
  match r:
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.next{+u}:
      match h:
        case Inl{ez}:
          Empty.absurd(Q(u), cg.rnd.nd(Cr.Cir.Out.next{u}, {==}, ez))
        case Inr{ok}:
          ok
    case Cr.Cir.Out.halt{+k, +st2}:
      match h:
        case Inl{ez}:
          Empty.absurd(H(k, st2), cg.rnd.nd(Cr.Cir.Out.halt{k, st2}, {==}, ez))
        case Inr{ok}:
          ok
    case Cr.Cir.Out.br{+d, +st2}:
      match h:
        case Inl{ez}:
          cg.rnd.nd(Cr.Cir.Out.br{d, st2}, {==}, ez)
        case Inr{ok}:
          ok
    case Cr.Cir.Out.trap{}:
      match h:
        case Inl{ez}:
          cg.rnd.nd(Cr.Cir.Out.trap{}, {==}, ez)
        case Inr{ok}:
          ok

def cg.rnd.out(+p: Nat, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.with(funcs, s, st, b, Q, H)) -> CgRoundOut(Cr.Cir.exec.with(p, funcs, s, st), Q, H):
  match t:
    case Tuple{+f, ok}:
      cg.rnd.out.of(Cr.Cir.exec.go(p, funcs, False{}, s, st), Lg.Lim(st), b, Q, H,
        LgP.lg.tot.any_go(Cr.Cir.exec.go(p, funcs, False{}, s, st), f, p, funcs, False{}, s, st, b, Q, H, {==}, ok))

# The VM round law on the codegen state
def cg.round.vm(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +s: A.AS, +cap: Nat,
  dp: Mv.Dispatch(extra, x, s, cap),
  +j: {CgJ(x, meta, st, s) == True{} : Bool}
) -> Lg.Tot.with(R.Funcs(extra), Mc.Mach.round(), st, Mv.Budget.c(x, st, s, cap), Mv.NextMC(x, st, s, cap), Mv.HaltM(x, s)):
  SR.sr.round(extra, x, st, s, K.bool.and_l(R.MInv(x, st, s), A.AS.ok0(Hp.Cx.ds(x), s), j),
    K.bool.and_r(R.MInv(x, st, s), A.AS.ok0(Hp.Cx.ds(x), s), j), cap, dp)

# CgRoundOut is monotone in its posts
def cg.rout.map(o: Cr.Cir.Out, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  -H1: U32 -> Cr.Cir.State -> Type, -H2: U32 -> Cr.Cir.State -> Type,
  fq: @+u:Cr.Cir.State -> Q1(u) -> Q2(u), fh: @+k:U32 -> @+st2:Cr.Cir.State -> H1(k, st2) -> H2(k, st2),
  h: CgRoundOut(o, Q1, H1)) -> CgRoundOut(o, Q2, H2):
  match o:
    case Cr.Cir.Out.next{+u}:
      fq(u, h)
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{+k, +st2}:
      fh(k, st2, h)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      Unit{}

# Obligation 4 (Bound.any): partial correctness of Mach.round() at any fuel p,
# from the per-fuel VM round (cg.round.any)
def cg.round.safe(
  +p: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +s: A.AS,
  ra: CgRoundOut(Cr.Cir.exec.with(p, R.Funcs(extra), Mc.Mach.round(), st),
    u => cg.NextA(x, st, s, u), k => st2 => Mv.HaltM(x, s, k, st2))
) -> CgRoundOut(Cr.Cir.exec.with(p, R.Funcs(extra), Mc.Mach.round(), st),
  u => CgRnd.any(x, meta, s, u),
  k => st2 => CgHR(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  cg.rout.map(Cr.Cir.exec.with(p, R.Funcs(extra), Mc.Mach.round(), st),
    u => cg.NextA(x, st, s, u), u => CgRnd.any(x, meta, s, u),
    k => st2 => Mv.HaltM(x, s, k, st2), k => st2 => CgHR(Hp.Cx.ds(x), A.AS.term(s), k, st2),
    +u => h => cg.rnd.nexta(x, meta, st, s, u, h),
    +k => +st2 => h => cg.rnd.halt(x, s, k, st2, h), ra)

# Obligation 5 (Bound.fin): total termination + memory cap of Mach.round()
def cg.round.tot(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +s: A.AS, +kk: Nat, +S: Nat, +cap: Nat,
  dp: Mv.Dispatch(extra, x, s, cap),
  +j: {CgJ(x, meta, st, s) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), A.AS.term(s), SS.Bound.fin{kk, S, cap}),
  +hnd: {Nat.is_le(Me.Need(Hp.Cx.ds(x), st, s), cap) == True{} : Bool},
  +hm: {Nat.is_le(Me.Mem.cells(st), cap) == True{} : Bool}
) -> Lg.Tot.with(R.Funcs(extra), Mc.Mach.round(), st, CgBudget(x, st, s, cap),
  u => CgRnd.fin(x, meta, st, s, cap, u),
  k => st2 => CgHR(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  +funcs = R.Funcs(extra)
  Lg.tot.wk.go(funcs, False{}, Mc.Mach.round(), st, CgBudget(x, st, s, cap), CgBudget(x, st, s, cap),
    Mv.NextMC(x, st, s, cap), u => CgRnd.fin(x, meta, st, s, cap, u),
    Mv.HaltM(x, s), k => st2 => CgHR(Hp.Cx.ds(x), A.AS.term(s), k, st2),
    LgP.lg.le_refl(CgBudget(x, st, s, cap)),
    +u => h => cg.rnd.nextc.fin(x, meta, st, s, cap, kk, S, tb, hnd, u, h),
    +k => +st2 => h => cg.rnd.halt(x, s, k, st2, h),
    cg.round.vm(x, meta, extra, st, s, cap, dp, j))

# The dispatch premise of round.sim on a codegen state (open: agent disp,
# sem_round_disp.bend)
def cg.round.disp(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  hd: SS.DispatchOk(I.Cx.of(ds, k, first), CgMeta(ds), CgExtra(ds), CgTrie(ds)),
  +s: A.AS, +kk: Nat, +S: Nat, +cap: Nat,
  +ok: {A.AS.ok0(ds, s) == True{} : Bool},
  tb: SS.TermBound(ds, A.AS.term(s), SS.Bound.fin{kk, S, cap}),
  +hpk: {Nat.is_le(Me.Peak(ds, 6144n, S), cap) == True{} : Bool}
) -> Mv.Dispatch(CgExtra(ds), I.Cx.of(ds, k, first), s, cap):
  RD.rdp.round_disp(p, ds, i, m, k, len, pg, lim, first, rd, small, cg.start.unf(ds, i, m, k, len, pg, lim, first, hs), hd, s, kk, S, cap, ok, tb, hpk)

# The per-fuel dispatch premise of round_any on a codegen state (open: agent
# disp, sem_round_disp.bend)
def cg.round.dispa(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  hd: SS.DispatchOk(I.Cx.of(ds, k, first), CgMeta(ds), CgExtra(ds), CgTrie(ds)),
  +s: A.AS,
  +ok: {A.AS.ok0(ds, s) == True{} : Bool}
) -> RA.ra.DispatchA(CgExtra(ds), I.Cx.of(ds, k, first), s):
  RD.rdp.round_dispa(p, ds, i, m, k, len, pg, lim, first, rd, small, cg.start.unf(ds, i, m, k, len, pg, lim, first, hs), hd, s, ok)

# The per-fuel VM round on a codegen state (Bound.any)
def cg.round.any(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  hd: SS.DispatchOk(I.Cx.of(ds, k, first), CgMeta(ds), CgExtra(ds), CgTrie(ds)),
  +st: Cr.Cir.State, +s: A.AS,
  +j: {CgJ(I.Cx.of(ds, k, first), CgMeta(ds), st, s) == True{} : Bool}
) -> CgRoundOut(Cr.Cir.exec.with(f, R.Funcs(CgExtra(ds)), Mc.Mach.round(), st),
  u => cg.NextA(I.Cx.of(ds, k, first), st, s, u), q => st2 => Mv.HaltM(I.Cx.of(ds, k, first), s, q, st2)):
  +x = I.Cx.of(ds, k, first)
  +iv = K.bool.and_l(R.MInv(x, st, s), A.AS.ok0(ds, s), j)
  +ok = K.bool.and_r(R.MInv(x, st, s), A.AS.ok0(ds, s), j)
  cg.safe.of(Cr.Cir.exec.with(f, R.Funcs(CgExtra(ds)), Mc.Mach.round(), st),
    u => cg.NextA(x, st, s, u), q => st2 => Mv.HaltM(x, s, q, st2),
    RA.ra.round.sim.any(CgExtra(ds), x, st, s, iv, ok,
      cg.round.dispa(p, ds, i, m, k, len, pg, lim, first, rd, small, hs, hd, s, ok), f))

# =============================================================================
# 4. Image Length, Start, and Memory Budget Bridges (All Proved)
# =============================================================================

# CgFuncs(ds) == R.Funcs(CgExtra(ds))
def cg.funcs.done(
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, acc: Cg.Cg.LoopAcc
) -> {CgS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, acc)) ==
      R.Funcs(Con{Cg.Cg.make_dispatch(List.reverse(&2, Cg.Cg.Compiled, SL.sl.acc.funcs(acc))),
        Cg.Cg.extract_funcs(List.reverse(&2, Cg.Cg.Compiled, SL.sl.acc.funcs(acc)))}) : List<&2, Cr.Cir.Func>}:
  match acc:
    case Cg.Cg.LoopAcc{_, _, _, _, _, _}:
      {==}

def cg.funcs.eq(+ds: List<&2, Bk.Def>) -> {CgFuncs(ds) == R.Funcs(CgExtra(ds)) : List<&2, Cr.Cir.Func>}:
  %Equal.sym(List<&2, Cr.Cir.Func>, CgFuncs(ds), CgS.Result.funcs(Cg.Cg.compile(ds)), CgFuncs.eq(ds)) :
    {_ == R.Funcs(CgExtra(ds)) : List<&2, Cr.Cir.Func>}
  %Equal.sym(Cg.Cg.Result, Cg.Cg.compile(ds),
    Cg.Cg.compile.done(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.accum(ds)), Hp.CgMeta.compile.eq(ds)) :
    {CgS.Result.funcs(_) == R.Funcs(CgExtra(ds)) : List<&2, Cr.Cir.Func>}
  cg.funcs.done(ds, SL.sl.es(ds), SL.sl.ids(ds), SL.sl.refs(ds), SL.sl.acc(ds))

# 8-unrolled Nat counter matching Wasm.encode.len.go exactly (zero Word arithmetic)
def CgCount(k: Nat, +n: U32) -> U32:
  match k:
    case 0n:
      n
    case 1n+0n:
      U32.inc(n)
    case 2n+0n:
      U32.inc(U32.inc(n))
    case 3n+0n:
      U32.inc(U32.inc(U32.inc(n)))
    case 4n+0n:
      U32.inc(U32.inc(U32.inc(U32.inc(n))))
    case 5n+0n:
      U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))
    case 6n+0n:
      U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n))))))
    case 7n+0n:
      U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(n)))))))
    case 8n+r:
      CgCount(r, U32.add(n, 8))

def cg.encode_len.count(xs: List<&2, Cr.Cir.Cell>, +n: U32) ->
  {Cr.Wasm.encode.len.go(Cr.Cir.Cell, xs, n) == CgCount(List.length(&2, Cr.Cir.Cell, xs), n) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, rest}}}}}}}}:
      cg.encode_len.count(rest, U32.add(n, 8))

def cg.encode_len.eq(+ds: List<&2, Bk.Def>) ->
  {Cr.Wasm.encode.len(Cr.Cir.Cell, CgCells(ds)) == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}:
  +c1 = CgCells(ds)
  +c2 = Mc.Img.cells(ds)
  Equal.trans(U32, Cr.Wasm.encode.len(Cr.Cir.Cell, c1), CgCount(List.length(&2, Cr.Cir.Cell, c1), 0),
    Cr.Wasm.encode.len(Cr.Cir.Cell, c2),
    cg.encode_len.count(c1, 0),
    Equal.trans(U32, CgCount(List.length(&2, Cr.Cir.Cell, c1), 0), CgCount(List.length(&2, Cr.Cir.Cell, c2), 0),
      Cr.Wasm.encode.len(Cr.Cir.Cell, c2),
      Equal.cong(Nat, U32, z => CgCount(z, 0), List.length(&2, Cr.Cir.Cell, c1), List.length(&2, Cr.Cir.Cell, c2),
        Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, c1), List.length(&2, Cr.Cir.Cell, CgS.Result.cells(Cg.Cg.compile(ds))),
          List.length(&2, Cr.Cir.Cell, c2),
          Equal.cong(List<&2, Cr.Cir.Cell>, Nat, z => List.length(&2, Cr.Cir.Cell, z), c1, CgS.Result.cells(Cg.Cg.compile(ds)), CgCells.eq(ds)),
          CgP.cg.cells.len(ds))),
      Equal.sym(U32, Cr.Wasm.encode.len(Cr.Cir.Cell, c2), CgCount(List.length(&2, Cr.Cir.Cell, c2), 0), cg.encode_len.count(c2, 0))))

def cg.start.of(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}:
  %cg.encode_len.eq(ds) : {U32.is_eq(k, _) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len) &&
    I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg) &&
    U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))) == True{} : Bool}
  s

def cg.start.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> {Me.Start.ok(CgCells(ds), i, m) == True{} : Bool}:
  %MeI.so.ok.unf(CgCells(ds), i, m) : {_ == True{} : Bool}
  %Equal.sym(U32, Cr.Wasm.encode.len(Cr.Cir.Cell, CgCells(ds)), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), cg.encode_len.eq(ds)) :
    {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(_)), m) &&
      Me.Start.len(Wa.Wasm.length32(i), _, Cr.Cir.pages(Cr.Cir.input.at(_)), Wa.Wasm.min(m, 65536)) == True{} : Bool}
  %Equal.sym(Bool,
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)))), m) &&
      Me.Start.len(Wa.Wasm.length32(i), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)),
        Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)))), Wa.Wasm.min(m, 65536)),
    Me.Start.ok(Mc.Img.cells(ds), i, m), MeI.so.ok.unf(Mc.Img.cells(ds), i, m)) : {_ == True{} : Bool}
  Me.start.ok(p, ds, i, m, n, rd, big)

def cg.input.need(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {Nat.is_le(R.Input.budget(first, i), Pg.Program.need(p, i, n)) == True{} : Bool}:
  Me.input.need(p, ds, i, m, k, len, pg, lim, first, n, rd, cg.start.of(ds, i, m, k, len, pg, lim, first, hs))

def cg.need.lim(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> {Nat.is_le(Pg.Program.need(p, i, n), Lg.Lim(CgSt0(CgCells(ds), first, k, pg, lim, i))) == True{} : Bool}:
  Me.need.lim(p, ds, i, m, k, len, pg, lim, first, n, cg.start.of(ds, i, m, k, len, pg, lim, first, hs), big)

# Extract Lg.St.first(st) == Hp.Cx.fi(x) from CgMInv
def cg.fix.first(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) -> {Lg.St.first(st) == Hp.Cx.fi(x) : U32}:
  +c1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h1 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, h)
  +h2 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h1)
  +h3 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h2)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h3)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h4)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h7 = K.bool.and_l(c1 && c2 && c3, c4, h6)
  Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), SB.U32.eq(Hp.Cx.fi(x), Lg.St.first(st), K.bool.and_r(c1 && c2, c3, h7)))

def cg.minv.first(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, s: A.AS,
  iv: {CgMInv(x, meta, st, s) == True{} : Bool}) -> {Lg.St.first(st) == Hp.Cx.fi(x) : U32}:
  match s:
    case A.AS{+ret, +t, +fs}:
      +L = Hp.V.Live(st)
      +rs = {[Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}] : List<&2, Hp.Rt>}
      +sp = Lg.St.reg(st, Mc.R.sp())
      +hh = K.bool.and_r(R.MInv.mode(st, ret), SS.CgH(x, meta, Mc.Mach.regs(), st, L, rs, sp, fs, []), iv)
      +c1 = SS.Room(x, meta, Mc.Mach.regs(), st, L)
      +c2 = Hp.Cnt(Lg.St.cells(st), L, rs)
      +c3 = Hp.Clo(x, st, L)
      +c4 = SS.Rts(rs, x, meta, st)
      +c5 = SS.Frs(fs, x, meta, st, sp)
      +c6 = SS.Chs([], x, meta, st)
      +c7 = SS.Cov(x, st, L, rs, sp, fs, [])
      +h1 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
      +h2 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h1)
      +h3 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h2)
      +h4 = K.bool.and_l(c1 && c2 && c3, c4, h3)
      +h5 = K.bool.and_l(c1 && c2, c3, h4)
      +hrm = K.bool.and_l(c1, c2, h5)
      cg.fix.first(x, meta, Mc.Mach.regs(), st, K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, Mc.Mach.regs(), st), hrm))

def cg.vminv.first(+x: Hp.Cx, +st: Cr.Cir.State, s: A.AS,
  iv: {R.MInv(x, st, s) == True{} : Bool}) -> {Lg.St.first(st) == Hp.Cx.fi(x) : U32}:
  match s:
    case A.AS{+ret, +t, +fs}:
      +L = Hp.V.Live(st)
      +rs = {[Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}] : List<&2, Hp.Rt>}
      +hh = K.bool.and_r(R.MInv.mode(st, ret), Hp.H(x, st, L, rs, fs, []), iv)
      +c1 = Hp.Room(x, st, L)
      +c2 = Hp.Cnt(Lg.St.cells(st), L, rs)
      +c3 = Hp.Clo(x, st, L)
      +c4 = Hp.Rts(rs, x, st)
      +c5 = Hp.Frs(fs, x, st)
      +c6 = Hp.Chs([], x, st)
      +c7 = Hp.Cov(x, st, L, rs, fs, [])
      +h1 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
      +h2 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h1)
      +h3 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h2)
      +h4 = K.bool.and_l(c1 && c2 && c3, c4, h3)
      +h5 = K.bool.and_l(c1 && c2, c3, h4)
      +hrm = K.bool.and_l(c1, c2, h5)
      +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
      +f1 = Hp.ImgOK(x, Lg.St.cells(st))
      +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
      +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
      +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
      +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
      +f6 = U32.is_le(Lg.St.next(st), 268435456)
      +f7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
      +f8 = U32.is_zero(Lg.St.outn(st))
      +f9 = Hp.V.no_out(Lg.St.out(st))
      +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +g1 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hf)
      +g2 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g1)
      +g3 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g2)
      +g4 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g3)
      +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g4)
      +g6 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
      +g7 = K.bool.and_l(f1 && f2 && f3, f4, g6)
      Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), SB.U32.eq(Hp.Cx.fi(x), Lg.St.first(st), K.bool.and_r(f1 && f2, f3, g7)))

# CgBudget(x, st, s, Peak(ds, C, largest(p, i, n))) <= Program.need(p, i, n)
def cg.budget.need.of(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  +C: Nat, +st: Cr.Cir.State, +s: A.AS,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +iv: {R.MInv(I.Cx.of(ds, k, first), st, s) == True{} : Bool},
  +hC: {Nat.is_le(C, 6144n) == True{} : Bool},
  +hst: {Nat.is_le(Me.Stat(st), C) == True{} : Bool},
  +hm: {Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, C, Pg.Program.largest(p, i, n))) == True{} : Bool},
  sz: CgP2(N.Le(Pg.Term.size(A.AS.term(s)), Pg.Program.largest(p, i, n)), N.Le(Me.StepSize(ds, A.AS.term(s)), Pg.Program.largest(p, i, n)))
) -> {Nat.is_le(CgBudget(I.Cx.of(ds, k, first), st, s, Me.Peak(ds, C, Pg.Program.largest(p, i, n))), Pg.Program.need(p, i, n)) == True{} : Bool}:
  (ht_le, hu_le) = sz
  +hs0 = cg.start.of(ds, i, m, k, len, pg, lim, first, hs)
  +ek = MeI.mb.start.k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs0)
  +el = MeI.mb.start.len(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs0)
  +ef = MeI.mb.start.first(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs0)
  +x = I.Cx.of(ds, k, first)
  +hfi = cg.vminv.first(x, st, s, iv)
  +X = {1n+Nat.add(U32.to_nat(k), List.length(&2, Word(8n), i)) : Nat}
  +S0 = Pg.Program.largest(p, i, n)
  +P = Me.Peak(ds, C, S0)
  +hf0 = MeI.mb.first.le(i, k, len, first, el, ef)
  +hbr = MeI.mb.budget.room(ds, k, first, st, s, X, C, S0, hf0, hfi,
    N.toLe(Me.Stat(st), C, hst), ht_le, hu_le, N.toLe(Me.Mem.cells(st), P, hm))
  +hcap = N.le_trans(I.Cells.bytes(first, P), Nat.mul(16n, Nat.add(X, P)), MeI.mb.Room(ds, X, C, S0),
    N.mul_mono_r(16n, Nat.add(U32.to_nat(first), P), Nat.add(X, P), N.add_mono(U32.to_nat(first), X, P, P, hf0, N.le_refl(P))),
    N.le_add_r(Nat.mul(16n, Nat.add(X, P)), S0))
  +hroom = MeI.mb.room.need(p, ds, i, n, k, C, rd, ek, MeI.mb.le_6144(C, hC))
  MeI.me.fromT(Nat.is_le(CgBudget(x, st, s, P), Pg.Program.need(p, i, n)),
    N.le_trans(CgBudget(x, st, s, P), MeI.mb.Room(ds, X, C, S0), Pg.Program.need(p, i, n),
      MeI.mb.max.le(I.Cells.bytes(first, P), Me.Budget(x, st, s), MeI.mb.Room(ds, X, C, S0), hcap, hbr), hroom))

def cg.budget.need(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat, +j: Nat,
  +o: List<&2, Word(8n)>, +C: Nat, +st: Cr.Cir.State, +s: A.AS,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hj: {Nat.is_le(j, n) == True{} : Bool},
  +ht: {C.Tm.is(C.CSteps(j, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) == True{} : Bool},
  +iv: {R.MInv(I.Cx.of(ds, k, first), st, s) == True{} : Bool},
  +hC: {Nat.is_le(C, 6144n) == True{} : Bool},
  +hst: {Nat.is_le(Me.Stat(st), C) == True{} : Bool},
  +hm: {Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, C, Pg.Program.largest(p, i, n))) == True{} : Bool}
) -> {Nat.is_le(CgBudget(I.Cx.of(ds, k, first), st, s, Me.Peak(ds, C, Pg.Program.largest(p, i, n))), Pg.Program.need(p, i, n)) == True{} : Bool}:
  cg.budget.need.of(p, ds, i, m, k, len, pg, lim, first, n, C, st, s, rd, hs, iv, hC, hst, hm,
    MeI.mb.canon_term_sizes(p, ds, i, n, j, o, A.AS.term(s), rd, he, hj, ht))

# =============================================================================
# 5. Loop Partial Correctness (cg.post, cg.run.post)
# =============================================================================

def cg.ps.wk(o: Cr.Cir.Out, -H1: U32 -> Cr.Cir.State -> Type, -H2: U32 -> Cr.Cir.State -> Type, h: CgPs(o, H1),
  hh: @+s: U32 -> @+st: Cr.Cir.State -> H1(s, st) -> H2(s, st)) -> CgPs(o, H2):
  match o:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{+s, +st}:
      hh(s, st, h)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cg.ps.then(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, -H: U32 -> Cr.Cir.State -> Type, h: CgPs(o, H)) ->
  CgPs(Cr.Cir.exec.then(o, k), H):
  match o:
    case Cr.Cir.Out.next{st}:
      Empty.absurd(CgPs(k(st), H), h)
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cg.he.of.h0(+ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, -st2: Cr.Cir.State, +m: Nat, +u: Bk.Term,
  +em2: {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}, h0: CgHR0(ds, u, k, st2)) -> CgHE(ds, t, k, st2):
  match h0:
    case Inl{y}:
      (e0, r) = y
      (_, er) = r
      Inl{(e0, (m, (%Equal.sym(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), Some{u}, em2) :
        {Pg.Program.result(ds, _) == Some{List.reverse(&2, Word(8n), Lg.St.out(st2))} : Maybe<&2, List<&2, Word(8n)>>}; er)))}
    case Inr{y}:
      (e2, _) = y
      Inr{e2}

def cg.he.of.u(+ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, -st2: Cr.Cir.State, +m: Nat, +u: Bk.Term,
  p4: {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)) -> CgHE(ds, t, k, st2):
  match p4:
    case Tuple{em, h0}:
      cg.eq.bang(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), Some{u}, CgHE(ds, t, k, st2), em)(+em2 =>
        cg.he.of.h0(ds, t, k, st2, m, u, em2, h0))

def cg.he.of.m(+ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, -st2: Cr.Cir.State, +m: Nat,
  p2: &u:Bk.Term -> {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)) -> CgHE(ds, t, k, st2):
  match p2:
    case Tuple{u0, p3}:
      cg.term.bang(u => ({C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)) -> CgHE(ds, t, k, st2),
        u0, +u => p4 => cg.he.of.u(ds, t, k, st2, m, u, p4))(p3)

def cg.he.of(+ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, -st2: Cr.Cir.State, h: CgHR(ds, t, k, st2)) -> CgHE(ds, t, k, st2):
  match h:
    case Tuple{m0, p1}:
      cg.nat.bang(m => (&u:Bk.Term -> {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)) -> CgHE(ds, t, k, st2),
        m0, +m => p2 => cg.he.of.m(ds, t, k, st2, m, p2))(p1)

def cg.he.step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +m: Nat,
  +es: {C.CSteps(1n+m, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>}, -k: U32, -st2: Cr.Cir.State,
  h: CgHE(ds, t2, k, st2)) -> CgHE(ds, t, k, st2):
  match h:
    case Inl{y}:
      (e0, r) = y
      (+n, en) = r
      +ea = Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(1n+m, n), ds, Some{t}), C.CSteps(n, ds, C.CSteps(1n+m, ds, Some{t})),
        C.CSteps(n, ds, Some{t2}), cg.cs.add(1n+m, n, ds, Some{t}),
        Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(n, ds, z), C.CSteps(1n+m, ds, Some{t}), Some{t2}, es))
      Inl{(e0, (Nat.add(1n+m, n), (%Equal.sym(Maybe<Bk.Term>, C.CSteps(Nat.add(1n+m, n), ds, Some{t}), C.CSteps(n, ds, Some{t2}), ea) :
        {Pg.Program.result(ds, _) == Some{List.reverse(&2, Word(8n), Lg.St.out(st2))} : Maybe<&2, List<&2, Word(8n)>>}; en)))}
    case Inr{e2}:
      Inr{e2}

def cg.he.stuck(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term,
  st2_stuck: SS.Eval.stuck(ds, t2), -k: U32, +st2: Cr.Cir.State,
  h: CgHE(ds, t2, k, st2)) -> CgHE(ds, t, k, st2):
  match h:
    case Inl{y}:
      (_, r) = y
      (+n, +en) = r
      Empty.absurd(CgHE(ds, t, k, st2), cg.stuck.no_result(ds, t2, n, List.reverse(&2, Word(8n), Lg.St.out(st2)), st2_stuck, en))
    case Inr{e2}:
      Inr{e2}

def cg.post.next.stuck(
  +p: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +s: A.AS, +u: Cr.Cir.State, +s2: A.AS,
  ih: @+s2_: A.AS -> @+j2_: {CgJ(x, meta, u, s2_) == True{} : Bool} ->
    CgPs(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u), k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s2_), k, st2)),
  p2: {CgJ(x, meta, u, s2) == True{} : Bool} & SS.Eval.stuck(Hp.Cx.ds(x), A.AS.term(s2))
) -> CgPs(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u), k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  match p2:
    case Tuple{j2_, st2_s}:
      cg.eq.bang(Bool, CgJ(x, meta, u, s2), True{},
        CgPs(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u), k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s), k, st2)), j2_)(+j2b =>
        cg.ps.wk(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u),
          k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s2), k, st2),
          k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s), k, st2),
          ih(s2, j2b), k => +st2 => h => cg.he.stuck(Hp.Cx.ds(x), A.AS.term(s), A.AS.term(s2), st2_s, k, st2, h)))

def cg.post.next(
  +p: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +s: A.AS, +u: Cr.Cir.State, rn: CgRnd.any(x, meta, s, u),
  ih: @+s2: A.AS -> @+j2: {CgJ(x, meta, u, s2) == True{} : Bool} ->
    CgPs(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u), k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s2), k, st2))
) -> CgPs(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u), k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  match rn:
    case Inl{ad}:
      (+s2, r1) = ad
      (+j2, r2) = r1
      (+eq, _) = r2
      %eq : CgPs(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u), k => st2 => CgHE(Hp.Cx.ds(x), _, k, st2))
      ih(s2, j2)
    case Inr{Inl{sp}}:
      (+s2, r1) = sp
      (+j2, r2) = r1
      (+m, +es) = r2
      cg.ps.wk(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u),
        k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s2), k, st2),
        k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s), k, st2),
        ih(s2, j2), k => st2 => h => cg.he.step(Hp.Cx.ds(x), A.AS.term(s), A.AS.term(s2), m, es, k, st2, h))
    case Inr{Inr{Tuple{s2, Tuple{j2, st2_stuck}}}}:
      cg.as.bang(s2_ => ({CgJ(x, meta, u, s2_) == True{} : Bool} & SS.Eval.stuck(Hp.Cx.ds(x), A.AS.term(s2_))) ->
        CgPs(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u), k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s), k, st2)),
        s2, +s2_ => p2 => cg.post.next.stuck(p, x, meta, extra, s, u, s2_, ih, p2))((j2, st2_stuck))

def cg.post.go(
  r: Cr.Cir.Out, +p: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +s: A.AS,
  a: CgRoundOut(r, u => CgRnd.any(x, meta, s, u), k => st2 => CgHR(Hp.Cx.ds(x), A.AS.term(s), k, st2)),
  ih: @+u: Cr.Cir.State -> @+s2: A.AS -> @+j2: {CgJ(x, meta, u, s2) == True{} : Bool} ->
    CgPs(Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), u), k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s2), k, st2))
) -> CgPs(Cr.Cir.exec.then(Cr.Cir.exec.no_br(r), t => Cr.Cir.exec.with(p, R.Funcs(extra), CgLoop(), t)),
  k => st2 => CgHE(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  match r:
    case Cr.Cir.Out.next{+u}:
      cg.post.next(p, x, meta, extra, s, u, a, +s2 => +j2 => ih(u, s2, j2))
    case Cr.Cir.Out.br{_, _}:
      a
    case Cr.Cir.Out.halt{+k, +st2}:
      cg.he.of(Hp.Cx.ds(x), A.AS.term(s), k, st2, a)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      a
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cg.post(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +st: Cr.Cir.State, +s: A.AS,
  +j: {CgJ(I.Cx.of(ds, k, first), CgMeta(ds), st, s) == True{} : Bool}
) -> CgPs(Cr.Cir.exec.with(f, R.Funcs(CgExtra(ds)), CgLoop(), st), q => st2 => CgHE(ds, A.AS.term(s), q, st2)):
  match f:
    case 0n:
      Unit{}
    case 1n+p2:
      +x = I.Cx.of(ds, k, first)
      +meta = CgMeta(ds)
      +extra = CgExtra(ds)
      cg.post.go(Cr.Cir.exec.with(p2, R.Funcs(extra), Mc.Mach.round(), st), p2, x, meta, extra, s,
        cg.round.safe(p2, x, meta, extra, st, s,
          cg.round.any(p2, p, ds, i, m, k, len, pg, lim, first, rd, small, hs,
            cg.dispatch.ok(p, ds, i, m, k, len, pg, lim, first, rd, small, hs), st, s, j)),
        +u => +s2 => +j2 => cg.post(p2, p, ds, i, m, k, len, pg, lim, first, rd, small, hs, u, s2, j2))

# Start-state CgMInv, CgJ, and R.mode < nregs from CgIn
def cg.in.iv(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +h: {CgIn(ds, i, k, first, st) == True{} : Bool}) ->
  {CgMInv(I.Cx.of(ds, k, first), CgMeta(ds), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) == True{} : Bool}:
  +s0 = {A.AS{False{}, Pg.Program.start(i), []} : A.AS}
  K.bool.and_l(CgMInv(I.Cx.of(ds, k, first), CgMeta(ds), R.Mode0(st), s0), Nat.is_eq(R.Stat(R.Mode0(st)), 0n),
    K.bool.and_l(CgMInv(I.Cx.of(ds, k, first), CgMeta(ds), R.Mode0(st), s0) && Nat.is_eq(R.Stat(R.Mode0(st)), 0n),
      U32.is_zero(Lg.St.free(st)),
      K.bool.and_l(CgMInv(I.Cx.of(ds, k, first), CgMeta(ds), R.Mode0(st), s0) && Nat.is_eq(R.Stat(R.Mode0(st)), 0n) &&
        U32.is_zero(Lg.St.free(st)), Img.SI.CgIn.img(I.Cx.of(ds, k, first), R.Mode0(st)), h)))

# The VM invariant at the start, on the real state (open: SI.CgIn must give it)
def cg.in.vminv(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +h: {CgIn(ds, i, k, first, st) == True{} : Bool}) ->
  {R.MInv(I.Cx.of(ds, k, first), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) == True{} : Bool}:
  SIC.SIC.cgin.minv(ds, i, k, first, st, h)

def cg.j0(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +h: {CgIn(ds, i, k, first, st) == True{} : Bool}) ->
  {CgJ(I.Cx.of(ds, k, first), CgMeta(ds), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) == True{} : Bool}:
  +s0 = {A.AS{False{}, Pg.Program.start(i), []} : A.AS}
  K.bool.and_i(R.MInv(I.Cx.of(ds, k, first), R.Mode0(st), s0), A.AS.ok0(ds, s0),
    cg.in.vminv(ds, i, k, first, st, h), C.canon.start(i))

def cg.hr0(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +iv: {CgIn(ds, i, k, first, st) == True{} : Bool}) -> {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st)) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +st1 = R.Mode0(st)
  +em = cg.mb.u32.is(Lg.Reg(st1, Mc.R.mode()), 0, K.bool.and_l(R.MInv.mode(st1, False{}),
    SS.CgH(x, CgMeta(ds), Mc.Mach.regs(), st1, Hp.V.Live(st1),
      [Hp.Rt{Lg.St.reg(st1, Mc.R.focus()), 0n, Pg.Program.start(i)}], Lg.St.reg(st1, Mc.R.sp()), [], []),
    cg.in.iv(ds, i, k, first, st, iv)))
  (%Lg.nregs.set(st, Mc.R.mode(), 0) : {Nat.is_lt(Mc.R.mode(), _) == True{} : Bool}; Lg.reg.lt(st1, Mc.R.mode(), 0, em))

def cg.exec.set.with(n: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +v: U32,
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Cr.Cir.exec.with(n, funcs, Cr.Cir.Stmt.set{r, e}, st) == Cr.Cir.Out.next{Lg.St.set(st, r, v)} : Cr.Cir.Out}:
  match n:
    case 0n:
      Lg.exec.set(0n, r, e, st, v, he, hr)
    case 1n+p:
      Lg.exec.set(1n+p, r, e, st, v, he, hr)

def CgNd(o: Cr.Cir.Out) -> Type:
  match o:
    case Cr.Cir.Out.not_done{}:
      Empty
    case _:
      Unit

def cg.nd(-o: Cr.Cir.Out, e: {o == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, u: CgNd(o)) -> Empty:
  %e : CgNd(_)
  u

def cg.run.rest(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +st: Cr.Cir.State,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +iv: {CgIn(ds, i, k, first, st) == True{} : Bool}
) -> CgPs(Cr.Cir.exec.with(n, CgFuncs(ds), CgRest(), st), q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)):
  +set = Mc.M.set(Mc.R.mode(), Mc.M.c(0))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, CgFuncs(ds), CgRest(), st),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, CgFuncs(ds), set, st), t => Cr.Cir.exec.with(n, CgFuncs(ds), CgTail(), t)),
    LgP.lg.exec.seq.go(n, CgFuncs(ds), False{}, set, CgTail(), st)) : CgPs(_, q => st2 => CgHE(ds, Pg.Program.start(i), q, st2))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, CgFuncs(ds), set, st), Cr.Cir.Out.next{Lg.St.set(st, Mc.R.mode(), 0)},
    cg.exec.set.with(n, CgFuncs(ds), Mc.R.mode(), Mc.M.c(0), st, 0, {==}, cg.hr0(ds, i, k, first, st, iv))) :
    CgPs(Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(n, CgFuncs(ds), CgTail(), t)), q => st2 => CgHE(ds, Pg.Program.start(i), q, st2))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, CgFuncs(ds), CgTail(), R.Mode0(st)),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, CgFuncs(ds), CgLoop(), R.Mode0(st)), t => Cr.Cir.exec.with(n, CgFuncs(ds), Cr.Cir.Stmt.nop{}, t)),
    LgP.lg.exec.seq.go(n, CgFuncs(ds), False{}, CgLoop(), Cr.Cir.Stmt.nop{}, R.Mode0(st))) : CgPs(_, q => st2 => CgHE(ds, Pg.Program.start(i), q, st2))
  cg.ps.then(Cr.Cir.exec.with(n, CgFuncs(ds), CgLoop(), R.Mode0(st)), t => Cr.Cir.exec.with(n, CgFuncs(ds), Cr.Cir.Stmt.nop{}, t),
    q => st2 => CgHE(ds, Pg.Program.start(i), q, st2),
    (%Equal.sym(List<&2, Cr.Cir.Func>, CgFuncs(ds), R.Funcs(CgExtra(ds)), cg.funcs.eq(ds)) :
      CgPs(Cr.Cir.exec.with(n, _, CgLoop(), R.Mode0(st)), q => st2 => CgHE(ds, Pg.Program.start(i), q, st2));
      cg.post(n, p, ds, i, m, k, len, pg, lim, first, rd, small, hs, R.Mode0(st),
        A.AS{False{}, Pg.Program.start(i), []}, cg.j0(ds, i, k, first, st, iv))))

def cg.run.post.go(
  r: Cr.Cir.Out, +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +st0: Cr.Cir.State,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  a: Or({r == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(r, Lg.Lim(st0), R.Input.budget(first, i),
    st => {CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No))
) -> CgPs(Cr.Cir.exec.then(r, st => Cr.Cir.exec.with(n, CgFuncs(ds), CgRest(), st)),
  q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)):
  match r:
    case Cr.Cir.Out.next{+st}:
      match a:
        case Inl{e}:
          Empty.absurd(CgPs(Cr.Cir.exec.with(n, CgFuncs(ds), CgRest(), st),
            q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)), cg.nd(Cr.Cir.Out.next{st}, e, Unit{}))
        case Inr{hi}:
          cg.eq.bang(Bool, CgIn(ds, i, k, first, st), True{},
            CgPs(Cr.Cir.exec.with(n, CgFuncs(ds), CgRest(), st), q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)), hi)(+iv =>
            cg.run.rest(n, p, ds, i, m, k, len, pg, lim, first, st, rd, small, hs, iv))
    case Cr.Cir.Out.br{+d, +u}:
      match a:
        case Inl{e}:
          cg.nd(Cr.Cir.Out.br{d, u}, e, Unit{})
        case Inr{z}:
          z
    case Cr.Cir.Out.halt{+s, +st2}:
      match a:
        case Inl{e}:
          Empty.absurd(CgHE(ds, Pg.Program.start(i), s, st2), cg.nd(Cr.Cir.Out.halt{s, st2}, e, Unit{}))
        case Inr{z}:
          Empty.absurd(CgHE(ds, Pg.Program.start(i), s, st2), z)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      match a:
        case Inl{e}:
          cg.nd(Cr.Cir.Out.trap{}, e, Unit{})
        case Inr{z}:
          z
    case Cr.Cir.Out.not_done{}:
      Unit{}

def cg.run.post(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> CgPs(Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)),
  q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)):
  +st0 = CgSt0(CgCells(ds), first, k, pg, lim, i)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), st0),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, CgFuncs(ds), Mc.M.input(), st0), t => Cr.Cir.exec.with(n, CgFuncs(ds), CgRest(), t)),
    LgP.lg.exec.seq.go(n, CgFuncs(ds), False{}, Mc.M.input(), CgRest(), st0)) : CgPs(_, q => st2 => CgHE(ds, Pg.Program.start(i), q, st2))
  cg.run.post.go(Cr.Cir.exec.with(n, CgFuncs(ds), Mc.M.input(), st0), n, p, ds, i, m, k, len, pg, lim, first, st0, rd, small, s,
    Lg.tot.any.go(CgFuncs(ds), False{}, Mc.M.input(), st0, R.Input.budget(first, i),
      st => {CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No,
      cg.input.spec(p, ds, i, m, k, len, pg, lim, first, rd, small, s), n))

# =============================================================================
# 6. Unified Total Termination & Memory Loop (cg.mem_loop, cg.run.done, cg.run.mem)
# =============================================================================

def cg.good.done(+no_oom: Bool, -o: List<&2, Word(8n)>, r: Cr.Cir.Out, g: CgGood(no_oom, o, r)) ->
  {Lg.Out.done(r) == True{} : Bool}:
  match r:
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      Empty.absurd({Lg.Out.done(Cr.Cir.Out.not_done{}) == True{} : Bool}, g)

def cg.good.then(+no_oom: Bool, -o: List<&2, Word(8n)>, r: Cr.Cir.Out, f: Cr.Cir.State -> Cr.Cir.Out, g: CgGood(no_oom, o, r)) ->
  CgGood(no_oom, o, Cr.Cir.exec.then(r, f)):
  match r:
    case Cr.Cir.Out.next{st}:
      Empty.absurd(CgGood(no_oom, o, f(st)), g)
    case Cr.Cir.Out.br{_, _}:
      g
    case Cr.Cir.Out.halt{_, _}:
      g
    case Cr.Cir.Out.out_of_memory{}:
      g
    case Cr.Cir.Out.trap{}:
      g
    case Cr.Cir.Out.not_done{}:
      g

def cg.good.then_no_br(+no_oom: Bool, -o: List<&2, Word(8n)>, r: Cr.Cir.Out, f: Cr.Cir.State -> Cr.Cir.Out, g: CgGood(no_oom, o, r)) ->
  CgGood(no_oom, o, Cr.Cir.exec.then(Cr.Cir.exec.no_br(r), f)):
  match r:
    case Cr.Cir.Out.next{st}:
      Empty.absurd(CgGood(no_oom, o, f(st)), g)
    case Cr.Cir.Out.br{_, _}:
      g
    case Cr.Cir.Out.halt{_, _}:
      g
    case Cr.Cir.Out.out_of_memory{}:
      g
    case Cr.Cir.Out.trap{}:
      g
    case Cr.Cir.Out.not_done{}:
      g

def cg.next.fin(+no_oom: Bool, +o: List<&2, Word(8n)>, +funcs: List<&2, Cr.Cir.Func>, +f0: Nat, +n1: Nat,
  +st: Cr.Cir.State, +u: Cr.Cir.State,
  +er: {Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out},
  +g1: CgGood(no_oom, o, Cr.Cir.exec.with(n1, funcs, CgLoop(), u))) ->
  CgGood(no_oom, o, Cr.Cir.exec.with(1n+Nat.add(f0, n1), funcs, CgLoop(), st)):
  +n = Nat.add(f0, n1)
  +d0 = Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st), Cr.Cir.Out.next{u}, er)
  +e1 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, Mc.Mach.round(), st), Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st), Cr.Cir.Out.next{u},
    Lg.exec.more.go(f0, n1, funcs, False{}, Mc.Mach.round(), st, d0), er)
  +e2 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, CgLoop(), u), Cr.Cir.exec.with(Nat.add(n1, f0), funcs, CgLoop(), u),
    Cr.Cir.exec.with(n1, funcs, CgLoop(), u),
    Equal.cong(Nat, Cr.Cir.Out, g => Cr.Cir.exec.with(g, funcs, CgLoop(), u), n, Nat.add(n1, f0), LgP.lg.add_comm(f0, n1)),
    Lg.exec.more.go(n1, f0, funcs, False{}, CgLoop(), u, cg.good.done(no_oom, o, Cr.Cir.exec.with(n1, funcs, CgLoop(), u), g1)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, Mc.Mach.round(), st), Cr.Cir.Out.next{u}, e1) :
    CgGood(no_oom, o, Cr.Cir.exec.then(Cr.Cir.exec.no_br(_), t => Cr.Cir.exec.with(n, funcs, CgLoop(), t)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, CgLoop(), u), Cr.Cir.exec.with(n1, funcs, CgLoop(), u), e2) : CgGood(no_oom, o, _)
  g1

def cg.out.fin(+no_oom: Bool, -o: List<&2, Word(8n)>, +funcs: List<&2, Cr.Cir.Func>, +f0: Nat, -st: Cr.Cir.State, r: Cr.Cir.Out,
  er: {Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st) == r : Cr.Cir.Out}, g: CgGood(no_oom, o, r)) ->
  CgGood(no_oom, o, Cr.Cir.exec.with(1n+f0, funcs, CgLoop(), st)):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st), r, er) :
    CgGood(no_oom, o, Cr.Cir.exec.then(Cr.Cir.exec.no_br(_), t => Cr.Cir.exec.with(f0, funcs, CgLoop(), t)))
  cg.good.then_no_br(no_oom, o, r, t => Cr.Cir.exec.with(f0, funcs, CgLoop(), t), g)

def cg.fin.ex(+no_oom: Bool, +o: List<&2, Word(8n)>, +funcs: List<&2, Cr.Cir.Func>, +f0: Nat, +st: Cr.Cir.State, +u: Cr.Cir.State,
  +er: {Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out},
  g: &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, funcs, CgLoop(), u))) ->
  &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, funcs, CgLoop(), st)):
  match g:
    case Tuple{+n1, g1}:
      (1n+Nat.add(f0, n1), cg.next.fin(no_oom, o, funcs, f0, n1, st, u, er, g1))

def cg.halt.good.h0(+kk: Nat, +no_oom: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, +st2: Cr.Cir.State, +o: List<&2, Word(8n)>,
  +sm: Nat, +u: Bk.Term,
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +em2: {C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>},
  h0: CgHR0(ds, u, k, st2)) -> CgGood(no_oom, o, Cr.Cir.Out.halt{k, st2}):
  match h0:
    case Inl{y}:
      (e0, r) = y
      (+cn, er) = r
      +eu = cg.cs.halt_eq(sm, kk, ds, t, u, o, em2, cn, e)
      (e0, cg.mb.inj(List.reverse(&2, Word(8n), Lg.St.out(st2)), o,
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{List.reverse(&2, Word(8n), Lg.St.out(st2))}, Pg.Program.result(ds, Some{u}), Some{o},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Some{u}), Some{List.reverse(&2, Word(8n), Lg.St.out(st2))}, er), eu)))
    case Inr{y}:
      (_, r) = y
      (+cn, er) = r
      +eu = cg.cs.halt_eq(sm, kk, ds, t, u, o, em2, cn, e)
      Empty.absurd(CgGood(no_oom, o, Cr.Cir.Out.halt{k, st2}), cg.mb.ne(o,
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.result(ds, Some{u}), Some{o},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Some{u}), None{}, er), eu)))

def cg.halt.good.u(+kk: Nat, +no_oom: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, +st2: Cr.Cir.State, +o: List<&2, Word(8n)>,
  +sm: Nat, +u: Bk.Term,
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  p4: {C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)) -> CgGood(no_oom, o, Cr.Cir.Out.halt{k, st2}):
  match p4:
    case Tuple{em, h0}:
      cg.eq.bang(Maybe<Bk.Term>, C.CSteps(sm, ds, Some{t}), Some{u}, CgGood(no_oom, o, Cr.Cir.Out.halt{k, st2}), em)(+em2 =>
        cg.halt.good.h0(kk, no_oom, ds, t, k, st2, o, sm, u, e, em2, h0))

def cg.halt.good.sm(+kk: Nat, +no_oom: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, +st2: Cr.Cir.State, +o: List<&2, Word(8n)>,
  +sm: Nat,
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  p2: &u:Bk.Term -> {C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)) -> CgGood(no_oom, o, Cr.Cir.Out.halt{k, st2}):
  match p2:
    case Tuple{u0, p3}:
      cg.term.bang(u => ({C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)) ->
        CgGood(no_oom, o, Cr.Cir.Out.halt{k, st2}), u0, +u => p4 => cg.halt.good.u(kk, no_oom, ds, t, k, st2, o, sm, u, e, p4))(p3)

def cg.halt.good(+kk: Nat, +no_oom: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, +st2: Cr.Cir.State, +o: List<&2, Word(8n)>,
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  h: CgHR(ds, t, k, st2)) -> CgGood(no_oom, o, Cr.Cir.Out.halt{k, st2}):
  match h:
    case Tuple{sm0, p1}:
      cg.nat.bang(sm => (&u:Bk.Term -> {C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & CgHR0(ds, u, k, st2)) ->
        CgGood(no_oom, o, Cr.Cir.Out.halt{k, st2}), sm0, +sm => p2 => cg.halt.good.sm(kk, no_oom, ds, t, k, st2, o, sm, e, p2))(p1)

def cg.tot.elim(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -R: Type,
  tot: Lg.Tot.with(funcs, s, st, b, Q, H),
  k: @+f: Nat -> Lg.Ok(Cr.Cir.exec.with(f, funcs, s, st), Lg.Lim(st), b, Q, H) -> R) -> R:
  match tot:
    case Tuple{f0, ok0}:
      cg.nat.bang(f => Lg.Ok(Cr.Cir.exec.with(f, funcs, s, st), Lg.Lim(st), b, Q, H) ->
        (@+f2: Nat -> Lg.Ok(Cr.Cir.exec.with(f2, funcs, s, st), Lg.Lim(st), b, Q, H) -> R) -> R,
        f0, +f => ok => k1 => k1(f, ok))(ok0, k)

def cg.step.rem(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +sm: Nat, +kk: Nat, +o: List<&2, Word(8n)>,
  +es: {C.CSteps(1n+sm, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>},
  +hle: {Nat.is_le(1n+sm, kk) == True{} : Bool},
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.result(ds, C.CSteps(Nat.sub(kk, 1n+sm), ds, Some{t2})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  +kr = Nat.sub(kk, 1n+sm)
  +h1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(kr, ds, Some{t2}), C.CSteps(kr, ds, C.CSteps(1n+sm, ds, Some{t})),
    C.CSteps(kk, ds, Some{t}),
    Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(kr, ds, z), Some{t2}, C.CSteps(1n+sm, ds, Some{t}),
      Equal.sym(Maybe<Bk.Term>, C.CSteps(1n+sm, ds, Some{t}), Some{t2}, es)),
    Equal.trans(Maybe<Bk.Term>, C.CSteps(kr, ds, C.CSteps(1n+sm, ds, Some{t})), C.CSteps(Nat.add(1n+sm, kr), ds, Some{t}),
      C.CSteps(kk, ds, Some{t}),
      Equal.sym(Maybe<Bk.Term>, C.CSteps(Nat.add(1n+sm, kr), ds, Some{t}), C.CSteps(kr, ds, C.CSteps(1n+sm, ds, Some{t})),
        cg.cs.add(1n+sm, kr, ds, Some{t})),
      Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), Nat.add(1n+sm, kr), kk, cg.sub.add(1n+sm, kk, hle))))
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(kr, ds, Some{t2})),
    Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})), Some{o},
    Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z), C.CSteps(kr, ds, Some{t2}), C.CSteps(kk, ds, Some{t}), h1), e)

def cg.done.r(
  r: Cr.Cir.Out, +no_oom: Bool, +funcs: List<&2, Cr.Cir.Func>, +f0: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +kk: Nat, +o: List<&2, Word(8n)>,
  +er: {Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st) == r : Cr.Cir.Out},
  ok: Lg.Ok(r, Lg.Lim(st), CgBudget(x, st, s, cap), u => CgRnd.fin(x, meta, st, s, cap, u),
    k => st2 => CgHR(Hp.Cx.ds(x), A.AS.term(s), k, st2)),
  +e: {Pg.Program.result(Hp.Cx.ds(x), C.CSteps(kk, Hp.Cx.ds(x), Some{A.AS.term(s)})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  oom: {Nat.is_lt(Lg.Lim(st), CgBudget(x, st, s, cap)) == True{} : Bool} -> CgOom(no_oom),
  ia: @+u: Cr.Cir.State -> @+s2: A.AS -> @+er2: {Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out} ->
    @+j2: {CgJ(x, meta, u, s2) == True{} : Bool} -> @+rm: {CgNext.mem(st, cap, u) == True{} : Bool} ->
    @+eq: {A.AS.term(s2) == A.AS.term(s) : Bk.Term} -> {Nat.is_lt(A.AS.w(s2), A.AS.w(s)) == True{} : Bool} ->
    &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, funcs, CgLoop(), u)),
  ist: @+u: Cr.Cir.State -> @+s2: A.AS -> @+sm: Nat -> @+er2: {Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out} ->
    @+j2: {CgJ(x, meta, u, s2) == True{} : Bool} -> @+rm: {CgNext.mem(st, cap, u) == True{} : Bool} ->
    @+es: {C.CSteps(1n+sm, Hp.Cx.ds(x), Some{A.AS.term(s)}) == Some{A.AS.term(s2)} : Maybe<Bk.Term>} ->
    &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, funcs, CgLoop(), u))
) -> &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, funcs, CgLoop(), st)):
  match r:
    case Cr.Cir.Out.next{+u}:
      match ok:
        case Inl{ad}:
          (+s2, r1) = ad
          (+j2, r2) = r1
          (+rm, r3) = r2
          (+eq, lt) = r3
          cg.fin.ex(no_oom, o, funcs, f0, st, u, er, ia(u, s2, er, j2, rm, eq, lt))
        case Inr{sp}:
          (+s2, r1) = sp
          (+j2, r2) = r1
          (+rm, r3) = r2
          (+sm, +es) = r3
          cg.fin.ex(no_oom, o, funcs, f0, st, u, er, ist(u, s2, sm, er, j2, rm, es))
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(&n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, funcs, CgLoop(), st)), ok)
    case Cr.Cir.Out.halt{+k, +st2}:
      (1n+f0, cg.out.fin(no_oom, o, funcs, f0, st, Cr.Cir.Out.halt{k, st2}, er,
        cg.halt.good(kk, no_oom, Hp.Cx.ds(x), A.AS.term(s), k, st2, o, e, ok)))
    case Cr.Cir.Out.out_of_memory{}:
      (1n+f0, cg.out.fin(no_oom, o, funcs, f0, st, Cr.Cir.Out.out_of_memory{}, er, oom(ok)))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(&n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, funcs, CgLoop(), st)), ok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(&n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, funcs, CgLoop(), st)), ok)

def cg.ms.ht(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +c: Nat, +jj: Nat, +st: Cr.Cir.State, +s: A.AS,
  +hs: {CgMs(p, ds, cells, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool}
) -> {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) == True{} : Bool}:
  +S = Pg.Program.largest(p, i, n)
  +L0 = Lg.Lim(CgSt0(cells, first, k, pg, lim, i))
  +ht = C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s))
  +h1 = K.bool.and_l(ht && Nat.is_eq(Lg.Lim(st), L0) && Nat.is_le(Me.Stat(st), c), Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs)
  +h2 = K.bool.and_l(ht && Nat.is_eq(Lg.Lim(st), L0), Nat.is_le(Me.Stat(st), c), h1)
  K.bool.and_l(ht, Nat.is_eq(Lg.Lim(st), L0), h2)

def cg.ms.lim(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +c: Nat, +jj: Nat, +st: Cr.Cir.State, +s: A.AS,
  +hs: {CgMs(p, ds, cells, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool}
) -> {Nat.is_eq(Lg.Lim(st), Lg.Lim(CgSt0(cells, first, k, pg, lim, i))) == True{} : Bool}:
  +S = Pg.Program.largest(p, i, n)
  +L0 = Lg.Lim(CgSt0(cells, first, k, pg, lim, i))
  +ht = C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s))
  +h1 = K.bool.and_l(ht && Nat.is_eq(Lg.Lim(st), L0) && Nat.is_le(Me.Stat(st), c), Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs)
  +h2 = K.bool.and_l(ht && Nat.is_eq(Lg.Lim(st), L0), Nat.is_le(Me.Stat(st), c), h1)
  K.bool.and_r(ht, Nat.is_eq(Lg.Lim(st), L0), h2)

def cg.ms.stat(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +c: Nat, +jj: Nat, +st: Cr.Cir.State, +s: A.AS,
  +hs: {CgMs(p, ds, cells, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool}
) -> {Nat.is_le(Me.Stat(st), c) == True{} : Bool}:
  +S = Pg.Program.largest(p, i, n)
  +L0 = Lg.Lim(CgSt0(cells, first, k, pg, lim, i))
  +ht = C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s))
  +h1 = K.bool.and_l(ht && Nat.is_eq(Lg.Lim(st), L0) && Nat.is_le(Me.Stat(st), c), Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs)
  K.bool.and_r(ht && Nat.is_eq(Lg.Lim(st), L0), Nat.is_le(Me.Stat(st), c), h1)

def cg.ms.mem(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +c: Nat, +jj: Nat, +st: Cr.Cir.State, +s: A.AS,
  +hs: {CgMs(p, ds, cells, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool}
) -> {Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, Pg.Program.largest(p, i, n))) == True{} : Bool}:
  +S = Pg.Program.largest(p, i, n)
  +L0 = Lg.Lim(CgSt0(cells, first, k, pg, lim, i))
  +ht = C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s))
  K.bool.and_r(ht && Nat.is_eq(Lg.Lim(st), L0) && Nat.is_le(Me.Stat(st), c), Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs)

def cg.mem.adm(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +jj: Nat, +s: A.AS, +s2: A.AS,
  +eq: {A.AS.term(s2) == A.AS.term(s) : Bk.Term},
  +ht: {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) == True{} : Bool}) ->
  {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)) == True{} : Bool}:
  (%Equal.sym(Bk.Term, A.AS.term(s2), A.AS.term(s), eq) : {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), _) == True{} : Bool}; ht)

def cg.mem.stp(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +jj: Nat, +sm: Nat, +s: A.AS, +s2: A.AS,
  +es: {C.CSteps(1n+sm, ds, Some{A.AS.term(s)}) == Some{A.AS.term(s2)} : Maybe<Bk.Term>},
  +ht: {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) == True{} : Bool}) ->
  {C.Tm.is(C.CSteps(Nat.add(jj, 1n+sm), ds, Some{Pg.Program.start(i)}), A.AS.term(s2)) == True{} : Bool}:
  +e0 = cg.tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s), ht)
  +en = Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(jj, 1n+sm), ds, Some{Pg.Program.start(i)}),
    C.CSteps(1n+sm, ds, C.CSteps(jj, ds, Some{Pg.Program.start(i)})), Some{A.AS.term(s2)},
    cg.cs.add(jj, 1n+sm, ds, Some{Pg.Program.start(i)}),
    Equal.trans(Maybe<Bk.Term>, C.CSteps(1n+sm, ds, C.CSteps(jj, ds, Some{Pg.Program.start(i)})),
      C.CSteps(1n+sm, ds, Some{A.AS.term(s)}), Some{A.AS.term(s2)},
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(1n+sm, ds, z),
        C.CSteps(jj, ds, Some{Pg.Program.start(i)}), Some{A.AS.term(s)}, e0), es))
  (%Equal.sym(Maybe<Bk.Term>, C.CSteps(Nat.add(jj, 1n+sm), ds, Some{Pg.Program.start(i)}), Some{A.AS.term(s2)}, en) :
    {C.Tm.is(_, A.AS.term(s2)) == True{} : Bool}; C.term.is_eq_refl(A.AS.term(s2)))

def cg.mem.next(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +cells: List<&2, Cr.Cir.Cell>, +funcs: List<&2, Cr.Cir.Func>,
  +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +c: Nat, +jj: Nat, +f0: Nat, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State,
  +jn: Nat, +s2: A.AS,
  +hs: {CgMs(p, ds, cells, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool},
  +rm: {CgNext.mem(st, Me.Peak(ds, c, Pg.Program.largest(p, i, n)), u) == True{} : Bool},
  +er: {Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out},
  +ht2: {C.Tm.is(C.CSteps(jn, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)) == True{} : Bool}
) -> {CgMs(p, ds, cells, i, k, pg, lim, first, n, c, jn, u, s2) == True{} : Bool}:
  +S = Pg.Program.largest(p, i, n)
  +P = Me.Peak(ds, c, S)
  +L0 = Lg.Lim(CgSt0(cells, first, k, pg, lim, i))
  +hl_eq = cg.ms.lim(p, ds, cells, i, k, pg, lim, first, n, c, jj, st, s, hs)
  +hst = cg.ms.stat(p, ds, cells, i, k, pg, lim, first, n, c, jj, st, s, hs)
  +hm = cg.ms.mem(p, ds, cells, i, k, pg, lim, first, n, c, jj, st, s, hs)
  +el = K.nat.is_eq_ok(Lg.Lim(st), L0, hl_eq)
  +el2 = Equal.trans(Nat, Lg.Lim(u), Lg.Lim(st), L0,
    LgP.lg.lim.eq(u, st, Lg.frame.fixed.go(f0, funcs, False{}, Mc.Mach.round(), st, u, er)), el)
  +hstat = cg.le.trans(Me.Stat(u), Me.Stat(st), c, K.bool.and_l(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), Nat.max(Me.Mem.cells(st), P)), rm), hst)
  +hmem = cg.le.trans(Me.Mem.cells(u), Nat.max(Me.Mem.cells(st), P), P,
    K.bool.and_r(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), Nat.max(Me.Mem.cells(st), P)), rm),
    cg.max.le(Me.Mem.cells(st), P, P, hm, LgP.lg.le_refl(P)))
  K.bool.and_i(C.Tm.is(C.CSteps(jn, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)) && Nat.is_eq(Lg.Lim(u), L0) && Nat.is_le(Me.Stat(u), c),
    Nat.is_le(Me.Mem.cells(u), P),
    K.bool.and_i(C.Tm.is(C.CSteps(jn, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)) && Nat.is_eq(Lg.Lim(u), L0), Nat.is_le(Me.Stat(u), c),
      K.bool.and_i(C.Tm.is(C.CSteps(jn, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)), Nat.is_eq(Lg.Lim(u), L0), ht2,
        (%el2 : {Nat.is_eq(Lg.Lim(u), _) == True{} : Bool}; K.nat.is_eq_refl(Lg.Lim(u)))),
      hstat),
    hmem)

def CgLimOk(
  no_oom: Bool, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +k: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat
) -> Data:
  match no_oom:
    case True{}:
      {Nat.is_le(Pg.Program.need(p, i, n), Lg.Lim(CgSt0(CgCells(ds), first, k, pg, lim, i))) == True{} : Bool}
    case False{}:
      Unit

def cg.oom.handler(
  no_oom: Bool,
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat, +o: List<&2, Word(8n)>,
  +c: Nat, +jj: Nat, +kk: Nat, +st: Cr.Cir.State, +s: A.AS,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hf: {CgMf(p, ds, CgCells(ds), i, m, k, len, pg, lim, first, n, c) == True{} : Bool},
  +hlim: CgLimOk(no_oom, p, ds, i, k, pg, lim, first, n),
  +hjk: {Nat.add(jj, kk) == n : Nat},
  +hs: {CgMs(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool},
  +iv: {R.MInv(I.Cx.of(ds, k, first), st, s) == True{} : Bool},
  z: {Nat.is_lt(Lg.Lim(st), CgBudget(I.Cx.of(ds, k, first), st, s, Me.Peak(ds, c, Pg.Program.largest(p, i, n)))) == True{} : Bool}
) -> CgOom(no_oom):
  match no_oom:
    case False{}:
      Unit{}
    case True{}:
      +S = Pg.Program.largest(p, i, n)
      +P = Me.Peak(ds, c, S)
      +L0 = Lg.Lim(CgSt0(CgCells(ds), first, k, pg, lim, i))
      +hstart = K.bool.and_l(I.Start(CgCells(ds), i, m, k, len, pg, lim, first), Nat.is_le(c, 6144n), hf)
      +hc = K.bool.and_r(I.Start(CgCells(ds), i, m, k, len, pg, lim, first), Nat.is_le(c, 6144n), hf)
      +ht = cg.ms.ht(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hl_eq = cg.ms.lim(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hst = cg.ms.stat(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hm = cg.ms.mem(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hj = {(%hjk : {Nat.is_le(jj, _) == True{} : Bool}; cg.le.add(jj, kk)) : {Nat.is_le(jj, n) == True{} : Bool}}
      +hb = cg.budget.need(p, ds, i, m, k, len, pg, lim, first, n, jj, o, c, st, s, rd, hstart, he, hj, ht, iv, hc, hst, hm)
      +el = K.nat.is_eq_ok(Lg.Lim(st), L0, hl_eq)
      +hl = {(%Equal.sym(Nat, Lg.Lim(st), L0, el) : {Nat.is_le(Pg.Program.need(p, i, n), _) == True{} : Bool}; hlim) :
        {Nat.is_le(Pg.Program.need(p, i, n), Lg.Lim(st)) == True{} : Bool}}
      cg.lt.abs(Lg.Lim(st), CgBudget(I.Cx.of(ds, k, first), st, s, P), z,
        cg.le.trans(CgBudget(I.Cx.of(ds, k, first), st, s, P), Pg.Program.need(p, i, n), Lg.Lim(st), hb, hl))

# Unified total termination + memory loop (no_oom = False for complete, True for memory)
def cg.mem_loop(
  lim_k: Nat, b: Nat, +no_oom: Bool,
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat, +o: List<&2, Word(8n)>,
  +c: Nat, +jj: Nat, +kk: Nat, +st: Cr.Cir.State, +s: A.AS,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hf: {CgMf(p, ds, CgCells(ds), i, m, k, len, pg, lim, first, n, c) == True{} : Bool},
  +hc6: {c == 6144n : Nat},
  +hlim: CgLimOk(no_oom, p, ds, i, k, pg, lim, first, n),
  +hk: {Nat.is_le(kk, lim_k) == True{} : Bool},
  +hw: {Nat.is_lt(A.AS.w(s), b) == True{} : Bool},
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{A.AS.term(s)})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hjk: {Nat.add(jj, kk) == n : Nat},
  +hs: {CgMs(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool},
  +j: {CgJ(I.Cx.of(ds, k, first), CgMeta(ds), st, s) == True{} : Bool}
) -> &r:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(r, R.Funcs(CgExtra(ds)), CgLoop(), st)):
  match lim_k b:
    case 0n 0n:
      Empty.absurd(&r:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(r, R.Funcs(CgExtra(ds)), CgLoop(), st)), cg.lt0(A.AS.w(s), hw))
    case 0n 1n+(+c2):
      +x = I.Cx.of(ds, k, first)
      +meta = CgMeta(ds)
      +funcs = R.Funcs(CgExtra(ds))
      +S = Pg.Program.largest(p, i, n)
      +cap = Me.Peak(ds, c, S)
      +B = CgBudget(x, st, s, cap)
      +hstart = K.bool.and_l(I.Start(CgCells(ds), i, m, k, len, pg, lim, first), Nat.is_le(c, 6144n), hf)
      +iv = K.bool.and_l(R.MInv(x, st, s), A.AS.ok0(ds, s), j)
      +ht = cg.ms.ht(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hst = cg.ms.stat(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hm = cg.ms.mem(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hj = {(%hjk : {Nat.is_le(jj, _) == True{} : Bool}; cg.le.add(jj, kk)) : {Nat.is_le(jj, n) == True{} : Bool}}
      +hnd = Me.need.peak(p, ds, i, n, jj, o, c, st, s, rd, he, hj, ht, hst)
      cg.tot.elim(funcs, Mc.Mach.round(), st, B, u => CgRnd.fin(x, meta, st, s, cap, u),
        q => st2 => CgHR(ds, A.AS.term(s), q, st2), &r:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(r, funcs, CgLoop(), st)),
        cg.round.tot(x, meta, CgExtra(ds), st, s, kk, S, cap,
          cg.round.disp(p, ds, i, m, k, len, pg, lim, first, rd, small, hstart,
            cg.dispatch.ok(p, ds, i, m, k, len, pg, lim, first, rd, small, hstart), s, kk, S, cap,
            K.bool.and_r(R.MInv(x, st, s), A.AS.ok0(ds, s), j),
            cg.term_bound(p, ds, i, n, jj, kk, o, A.AS.term(s), cap, rd, he, hjk, ht),
            {(%hc6 : {Nat.is_le(Me.Peak(ds, _, S), cap) == True{} : Bool}; LgP.lg.le_refl(cap)) :
              {Nat.is_le(Me.Peak(ds, 6144n, S), cap) == True{} : Bool}}), j,
          cg.term_bound(p, ds, i, n, jj, kk, o, A.AS.term(s), cap, rd, he, hjk, ht), hnd, hm),
        +f0 => ok0 =>
          cg.done.r(Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st), no_oom, funcs, f0, x, meta, st, s, cap, kk, o, {==}, ok0, e,
            z => cg.oom.handler(no_oom, p, ds, i, m, k, len, pg, lim, first, n, o, c, jj, kk, st, s, rd, he, hf, hlim, hjk, hs, iv, z),
            +u => +s2 => +er => +j2 => +rm => +eq => lt =>
              cg.mem_loop(0n, c2, no_oom, p, ds, i, m, k, len, pg, lim, first, n, o, c, jj, kk, u, s2, rd, small, he, hf, hc6, hlim, hk,
                cg.lt.step(A.AS.w(s2), A.AS.w(s), c2, lt, hw),
                (%Equal.sym(Bk.Term, A.AS.term(s2), A.AS.term(s), eq) :
                  {Pg.Program.result(ds, C.CSteps(kk, ds, Some{_})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e), hjk,
                cg.mem.next(p, ds, CgCells(ds), funcs, i, k, pg, lim, first, n, c, jj, f0, st, s, u, jj, s2, hs, rm, er,
                  cg.mem.adm(ds, i, jj, s, s2, eq, ht)), j2),
            +u => +s2 => +sm => +er => +j2 => +rm => +es =>
              K.bool.ff(&r:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(r, funcs, CgLoop(), u)),
                cg.le.trans(1n+sm, kk, 0n, cg.cs.le_of_step(sm, kk, ds, A.AS.term(s), A.AS.term(s2), o, es, e), hk))))
    case 1n+(+q) 0n:
      Empty.absurd(&r:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(r, R.Funcs(CgExtra(ds)), CgLoop(), st)), cg.lt0(A.AS.w(s), hw))
    case 1n+(+q) 1n+(+c2):
      +x = I.Cx.of(ds, k, first)
      +meta = CgMeta(ds)
      +funcs = R.Funcs(CgExtra(ds))
      +S = Pg.Program.largest(p, i, n)
      +cap = Me.Peak(ds, c, S)
      +B = CgBudget(x, st, s, cap)
      +hstart = K.bool.and_l(I.Start(CgCells(ds), i, m, k, len, pg, lim, first), Nat.is_le(c, 6144n), hf)
      +iv = K.bool.and_l(R.MInv(x, st, s), A.AS.ok0(ds, s), j)
      +ht = cg.ms.ht(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hst = cg.ms.stat(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hm = cg.ms.mem(p, ds, CgCells(ds), i, k, pg, lim, first, n, c, jj, st, s, hs)
      +hj = {(%hjk : {Nat.is_le(jj, _) == True{} : Bool}; cg.le.add(jj, kk)) : {Nat.is_le(jj, n) == True{} : Bool}}
      +hnd = Me.need.peak(p, ds, i, n, jj, o, c, st, s, rd, he, hj, ht, hst)
      cg.tot.elim(funcs, Mc.Mach.round(), st, B, u => CgRnd.fin(x, meta, st, s, cap, u),
        q2 => st2 => CgHR(ds, A.AS.term(s), q2, st2), &r:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(r, funcs, CgLoop(), st)),
        cg.round.tot(x, meta, CgExtra(ds), st, s, kk, S, cap,
          cg.round.disp(p, ds, i, m, k, len, pg, lim, first, rd, small, hstart,
            cg.dispatch.ok(p, ds, i, m, k, len, pg, lim, first, rd, small, hstart), s, kk, S, cap,
            K.bool.and_r(R.MInv(x, st, s), A.AS.ok0(ds, s), j),
            cg.term_bound(p, ds, i, n, jj, kk, o, A.AS.term(s), cap, rd, he, hjk, ht),
            {(%hc6 : {Nat.is_le(Me.Peak(ds, _, S), cap) == True{} : Bool}; LgP.lg.le_refl(cap)) :
              {Nat.is_le(Me.Peak(ds, 6144n, S), cap) == True{} : Bool}}), j,
          cg.term_bound(p, ds, i, n, jj, kk, o, A.AS.term(s), cap, rd, he, hjk, ht), hnd, hm),
        +f0 => ok0 =>
          cg.done.r(Cr.Cir.exec.with(f0, funcs, Mc.Mach.round(), st), no_oom, funcs, f0, x, meta, st, s, cap, kk, o, {==}, ok0, e,
            z => cg.oom.handler(no_oom, p, ds, i, m, k, len, pg, lim, first, n, o, c, jj, kk, st, s, rd, he, hf, hlim, hjk, hs, iv, z),
            +u => +s2 => +er => +j2 => +rm => +eq => lt =>
              cg.mem_loop(1n+q, c2, no_oom, p, ds, i, m, k, len, pg, lim, first, n, o, c, jj, kk, u, s2, rd, small, he, hf, hc6, hlim, hk,
                cg.lt.step(A.AS.w(s2), A.AS.w(s), c2, lt, hw),
                (%Equal.sym(Bk.Term, A.AS.term(s2), A.AS.term(s), eq) :
                  {Pg.Program.result(ds, C.CSteps(kk, ds, Some{_})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e), hjk,
                cg.mem.next(p, ds, CgCells(ds), funcs, i, k, pg, lim, first, n, c, jj, f0, st, s, u, jj, s2, hs, rm, er,
                  cg.mem.adm(ds, i, jj, s, s2, eq, ht)), j2),
            +u => +s2 => +sm => +er => +j2 => +rm => +es => (
              +hle = cg.cs.le_of_step(sm, kk, ds, A.AS.term(s), A.AS.term(s2), o, es, e)
              +hjk2 = Equal.trans(Nat, Nat.add(Nat.add(jj, 1n+sm), Nat.sub(kk, 1n+sm)),
                Nat.add(jj, Nat.add(1n+sm, Nat.sub(kk, 1n+sm))), n,
                cg.add.assoc(jj, 1n+sm, Nat.sub(kk, 1n+sm)),
                Equal.trans(Nat, Nat.add(jj, Nat.add(1n+sm, Nat.sub(kk, 1n+sm))), Nat.add(jj, kk), n,
                  Equal.cong(Nat, Nat, z => Nat.add(jj, z), Nat.add(1n+sm, Nat.sub(kk, 1n+sm)), kk, cg.sub.add(1n+sm, kk, hle)), hjk))
              cg.mem_loop(q, 1n+A.AS.w(s2), no_oom, p, ds, i, m, k, len, pg, lim, first, n, o, c,
                Nat.add(jj, 1n+sm), Nat.sub(kk, 1n+sm), u, s2, rd, small, he, hf, hc6, hlim,
                cg.sub.le(sm, kk, q, hle, hk), cg.lt.succ(A.AS.w(s2)),
                cg.step.rem(ds, A.AS.term(s), A.AS.term(s2), sm, kk, o, es, hle, e), hjk2,
                cg.mem.next(p, ds, CgCells(ds), funcs, i, k, pg, lim, first, n, c, jj, f0, st, s, u, Nat.add(jj, 1n+sm), s2, hs, rm, er,
                  cg.mem.stp(ds, i, jj, sm, s, s2, es, ht)), j2))))

# Composing M.input() + Mode0 + CgLoop() into Mach.code()
def cg.code.next(
  +no_oom: Bool, +o: List<&2, Word(8n)>, +funcs: List<&2, Cr.Cir.Func>, +f1: Nat, +n2: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +ei: {Cr.Cir.exec.with(f1, funcs, Mc.M.input(), st0) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  +hr: {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st)) == True{} : Bool},
  +g2: CgGood(no_oom, o, Cr.Cir.exec.with(n2, funcs, CgLoop(), R.Mode0(st)))
) -> CgGood(no_oom, o, Cr.Cir.exec.with(Nat.add(f1, n2), funcs, Mc.Mach.code(), st0)):
  +n = Nat.add(f1, n2)
  +set = Mc.M.set(Mc.R.mode(), Mc.M.c(0))
  +d1 = Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.with(f1, funcs, Mc.M.input(), st0), Cr.Cir.Out.next{st}, ei)
  +e1 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, Mc.M.input(), st0), Cr.Cir.exec.with(f1, funcs, Mc.M.input(), st0), Cr.Cir.Out.next{st},
    Lg.exec.more.go(f1, n2, funcs, False{}, Mc.M.input(), st0, d1), ei)
  +e5 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, CgLoop(), R.Mode0(st)), Cr.Cir.exec.with(Nat.add(n2, f1), funcs, CgLoop(), R.Mode0(st)),
    Cr.Cir.exec.with(n2, funcs, CgLoop(), R.Mode0(st)),
    Equal.cong(Nat, Cr.Cir.Out, g => Cr.Cir.exec.with(g, funcs, CgLoop(), R.Mode0(st)), n, Nat.add(n2, f1), LgP.lg.add_comm(f1, n2)),
    Lg.exec.more.go(n2, f1, funcs, False{}, CgLoop(), R.Mode0(st), cg.good.done(no_oom, o, Cr.Cir.exec.with(n2, funcs, CgLoop(), R.Mode0(st)), g2)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), st0),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, funcs, Mc.M.input(), st0), t => Cr.Cir.exec.with(n, funcs, CgRest(), t)),
    LgP.lg.exec.seq.go(n, funcs, False{}, Mc.M.input(), CgRest(), st0)) : CgGood(no_oom, o, _)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, Mc.M.input(), st0), Cr.Cir.Out.next{st}, e1) :
    CgGood(no_oom, o, Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(n, funcs, CgRest(), t)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, CgRest(), st),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, funcs, set, st), t => Cr.Cir.exec.with(n, funcs, CgTail(), t)),
    LgP.lg.exec.seq.go(n, funcs, False{}, set, CgTail(), st)) : CgGood(no_oom, o, _)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, set, st), Cr.Cir.Out.next{Lg.St.set(st, Mc.R.mode(), 0)},
    cg.exec.set.with(n, funcs, Mc.R.mode(), Mc.M.c(0), st, 0, {==}, hr)) : CgGood(no_oom, o, Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(n, funcs, CgTail(), t)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, CgTail(), R.Mode0(st)),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, funcs, CgLoop(), R.Mode0(st)), t => Cr.Cir.exec.with(n, funcs, Cr.Cir.Stmt.nop{}, t)),
    LgP.lg.exec.seq.go(n, funcs, False{}, CgLoop(), Cr.Cir.Stmt.nop{}, R.Mode0(st))) : CgGood(no_oom, o, _)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, funcs, CgLoop(), R.Mode0(st)), Cr.Cir.exec.with(n2, funcs, CgLoop(), R.Mode0(st)), e5) :
    CgGood(no_oom, o, Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(n, funcs, Cr.Cir.Stmt.nop{}, t)))
  cg.good.then(no_oom, o, Cr.Cir.exec.with(n2, funcs, CgLoop(), R.Mode0(st)), t => Cr.Cir.exec.with(n, funcs, Cr.Cir.Stmt.nop{}, t), g2)

def cg.code.oom(+o: List<&2, Word(8n)>, +funcs: List<&2, Cr.Cir.Func>, +f1: Nat, +st0: Cr.Cir.State,
  ei: {Cr.Cir.exec.with(f1, funcs, Mc.M.input(), st0) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}) ->
  CgGood(False{}, o, Cr.Cir.exec.with(f1, funcs, Mc.Mach.code(), st0)):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(f1, funcs, Mc.Mach.code(), st0),
    Cr.Cir.exec.then(Cr.Cir.exec.with(f1, funcs, Mc.M.input(), st0), t => Cr.Cir.exec.with(f1, funcs, CgRest(), t)),
    LgP.lg.exec.seq.go(f1, funcs, False{}, Mc.M.input(), CgRest(), st0)) : CgGood(False{}, o, _)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(f1, funcs, Mc.M.input(), st0), Cr.Cir.Out.out_of_memory{}, ei) :
    CgGood(False{}, o, Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(f1, funcs, CgRest(), t)))
  Unit{}

def cg.mode0.lim(+st: Cr.Cir.State) -> {Lg.Lim(R.Mode0(st)) == Lg.Lim(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cg.run.r.oom(
  no_oom: Bool, +kk: Nat,
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +o: List<&2, Word(8n)>, +f1: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +hlim: CgLimOk(no_oom, p, ds, i, k, pg, lim, first, kk),
  +er: {Cr.Cir.exec.with(f1, CgFuncs(ds), Mc.M.input(), CgSt0(CgCells(ds), first, k, pg, lim, i)) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out},
  ok1: {Nat.is_lt(Lg.Lim(CgSt0(CgCells(ds), first, k, pg, lim, i)), R.Input.budget(first, i)) == True{} : Bool}
) -> &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))):
  match no_oom:
    case False{}:
      (f1, cg.code.oom(o, CgFuncs(ds), f1, CgSt0(CgCells(ds), first, k, pg, lim, i), er))
    case True{}:
      +st0 = CgSt0(CgCells(ds), first, k, pg, lim, i)
      Empty.absurd(&n:Nat -> CgGood(True{}, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), st0)),
        cg.lt.abs(Lg.Lim(st0), R.Input.budget(first, i), ok1,
          cg.le.trans(R.Input.budget(first, i), Pg.Program.need(p, i, kk), Lg.Lim(st0),
            cg.input.need(p, ds, i, m, k, len, pg, lim, first, kk, rd, s), hlim)))

def cg.run.r.wrap(
  +no_oom: Bool, +ds: List<&2, Bk.Def>, +o: List<&2, Word(8n)>, +f1: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +er: {Cr.Cir.exec.with(f1, CgFuncs(ds), Mc.M.input(), st0) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  +hr: {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st)) == True{} : Bool},
  gl: &n2:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n2, R.Funcs(CgExtra(ds)), CgLoop(), R.Mode0(st)))
) -> &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), st0)):
  match gl:
    case Tuple{+n2, g2}:
      +g2f = {(%Equal.sym(List<&2, Cr.Cir.Func>, CgFuncs(ds), R.Funcs(CgExtra(ds)), cg.funcs.eq(ds)) :
        CgGood(no_oom, o, Cr.Cir.exec.with(n2, _, CgLoop(), R.Mode0(st))); g2) :
        CgGood(no_oom, o, Cr.Cir.exec.with(n2, CgFuncs(ds), CgLoop(), R.Mode0(st)))}
      (Nat.add(f1, n2), cg.code.next(no_oom, o, CgFuncs(ds), f1, n2, st0, st, er, hr, g2f))

def cg.run.r.next(
  +no_oom: Bool, +kk: Nat,
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +o: List<&2, Word(8n)>, +f1: Nat,
  +st: Cr.Cir.State,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hlim: CgLimOk(no_oom, p, ds, i, k, pg, lim, first, kk),
  +er: {Cr.Cir.exec.with(f1, CgFuncs(ds), Mc.M.input(), CgSt0(CgCells(ds), first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  +iv: {CgIn(ds, i, k, first, st) == True{} : Bool}
) -> &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))):
  +st0 = CgSt0(CgCells(ds), first, k, pg, lim, i)
  +st1 = R.Mode0(st)
  +s0 = {A.AS{False{}, Pg.Program.start(i), []} : A.AS}
  +c0 = Me.Stat(st1)
  +c = {6144n : Nat}
  +S = Pg.Program.largest(p, i, kk)
  +R0 = Nat.add(16n, Nat.add(Nat.add(Nat.mul(3n, S), Me.Half(S)), Nat.mul(4n, Me.Defs.big(ds))))
  +him = cg.input.mem(p, ds, i, m, k, len, pg, lim, first, kk, rd, small, s, f1, st, er)
  +hc = K.bool.and_l(Nat.is_le(c0, 6144n), Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, c0, S)), him)
  +hm0 = K.bool.and_r(Nat.is_le(c0, 6144n), Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, c0, S)), him)
  +hpk = MeI.me.fromT(Nat.is_le(Me.Peak(ds, c0, S), Me.Peak(ds, c, S)),
    N.add_mono(c0, c, R0, R0, N.toLe(c0, c, hc), N.le_refl(R0)))
  +hm = cg.le.trans(Me.Mem.cells(st1), Me.Peak(ds, c0, S), Me.Peak(ds, c, S), hm0, hpk)
  +el = Equal.trans(Nat, Lg.Lim(st1), Lg.Lim(st), Lg.Lim(st0), cg.mode0.lim(st),
    LgP.lg.lim.eq(st, st0, Lg.frame.fixed.go(f1, CgFuncs(ds), False{}, Mc.M.input(), st0, st, er)))
  +hs0 = K.bool.and_i(C.Tm.is(Some{Pg.Program.start(i)}, Pg.Program.start(i)) && Nat.is_eq(Lg.Lim(st1), Lg.Lim(st0)) && Nat.is_le(c0, c),
    Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, c, S)),
    K.bool.and_i(C.Tm.is(Some{Pg.Program.start(i)}, Pg.Program.start(i)) && Nat.is_eq(Lg.Lim(st1), Lg.Lim(st0)), Nat.is_le(c0, c),
      K.bool.and_i(C.Tm.is(Some{Pg.Program.start(i)}, Pg.Program.start(i)), Nat.is_eq(Lg.Lim(st1), Lg.Lim(st0)),
        C.term.is_eq_refl(Pg.Program.start(i)),
        (%el : {Nat.is_eq(Lg.Lim(st1), _) == True{} : Bool}; K.nat.is_eq_refl(Lg.Lim(st1)))),
      hc), hm)
  +ec = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(kk, ds, Some{Pg.Program.start(i)})),
    Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))), Some{o}, cg.cs.eval(ds, i, kk), e)
  cg.run.r.wrap(no_oom, ds, o, f1, st0, st, er, cg.hr0(ds, i, k, first, st, iv),
    cg.mem_loop(kk, 1n+A.AS.w(s0), no_oom, p, ds, i, m, k, len, pg, lim, first, kk, o, c, 0n, kk, st1, s0,
      rd, small, e,
      K.bool.and_i(I.Start(CgCells(ds), i, m, k, len, pg, lim, first), Nat.is_le(c, 6144n), s, LgP.lg.le_refl(c)), {==}, hlim,
      LgP.lg.le_refl(kk), cg.lt.succ(A.AS.w(s0)), ec, {==}, hs0, cg.j0(ds, i, k, first, st, iv)))

def cg.run.r(
  r: Cr.Cir.Out, +no_oom: Bool, +kk: Nat,
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +o: List<&2, Word(8n)>, +f1: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hlim: CgLimOk(no_oom, p, ds, i, k, pg, lim, first, kk),
  +er: {Cr.Cir.exec.with(f1, CgFuncs(ds), Mc.M.input(), CgSt0(CgCells(ds), first, k, pg, lim, i)) == r : Cr.Cir.Out},
  ok1: Lg.Ok(r, Lg.Lim(CgSt0(CgCells(ds), first, k, pg, lim, i)), R.Input.budget(first, i),
    st => {CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No)
) -> &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))):
  match r:
    case Cr.Cir.Out.next{+st}:
      cg.eq.bang(Bool, CgIn(ds, i, k, first, st), True{},
        &n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))), ok1)(+iv =>
        cg.run.r.next(no_oom, kk, p, ds, i, m, k, len, pg, lim, first, o, f1, st, rd, small, s, e, hlim, er, iv))
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(&n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(&n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.out_of_memory{}:
      cg.run.r.oom(no_oom, kk, p, ds, i, m, k, len, pg, lim, first, o, f1, rd, s, hlim, er, ok1)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(&n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(&n:Nat -> CgGood(no_oom, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))), ok1)

def cg.run.done(
  +kk: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +o: List<&2, Word(8n)>, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> &n:Nat -> CgGood(False{}, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))):
  +st0 = CgSt0(CgCells(ds), first, k, pg, lim, i)
  cg.tot.elim(CgFuncs(ds), Mc.M.input(), st0, R.Input.budget(first, i),
    st => {CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No,
    &n:Nat -> CgGood(False{}, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), st0)),
    cg.input.spec(p, ds, i, m, k, len, pg, lim, first, rd, small, s),
    +f1 => ok1 =>
      cg.run.r(Cr.Cir.exec.with(f1, CgFuncs(ds), Mc.M.input(), st0), False{}, kk, p, ds, i, m, k, len, pg, lim, first, o, f1, rd, small, s, e, Unit{}, {==}, ok1))

def cg.run.mem(
  +kk: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +o: List<&2, Word(8n)>, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +big: {Nat.is_le(Pg.Program.need(p, i, kk), Pg.Program.memory(m)) == True{} : Bool}
) -> &n:Nat -> CgGood(True{}, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))):
  +st0 = CgSt0(CgCells(ds), first, k, pg, lim, i)
  cg.tot.elim(CgFuncs(ds), Mc.M.input(), st0, R.Input.budget(first, i),
    st => {CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No,
    &n:Nat -> CgGood(True{}, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), st0)),
    cg.input.spec(p, ds, i, m, k, len, pg, lim, first, rd, small, s),
    +f1 => ok1 =>
      cg.run.r(Cr.Cir.exec.with(f1, CgFuncs(ds), Mc.M.input(), st0), True{}, kk, p, ds, i, m, k, len, pg, lim, first, o, f1, rd, small, s, e,
        cg.need.lim(p, ds, i, m, k, len, pg, lim, first, kk, s, big), {==}, ok1))

# =============================================================================
# 7. Cir.result.with Plumbing & Top-Level Layer B/C Exports
# =============================================================================

def cg.start(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +p: U32, +lim: U32,
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  +er: {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == Some{p} : Maybe<&2, U32>}) ->
  {I.Start(cells, i, m, k, len, p, lim, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))) == True{} : Bool}:
  +c1 = U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
  +c2 = U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m)
  +c3 = U32.is_eq(lim, Wa.Wasm.min(m, 65536))
  +c4 = I.Mb.is(Wa.Wasm.length32(i), len)
  +c5 = I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), p)
  +h1 = {(%ek : {U32.is_eq(k, _) == True{} : Bool}; SB.U32.is_eq.refl(k)) : {c1 == True{} : Bool}}
  +h3 = {(%elim : {U32.is_eq(lim, _) == True{} : Bool}; SB.U32.is_eq.refl(lim)) : {c3 == True{} : Bool}}
  +h4 = {(%Equal.sym(Maybe<&2, U32>, Wa.Wasm.length32(i), Some{len}, el) : {I.Mb.is(_, len) == True{} : Bool}; SB.U32.is_eq.refl(len)) : {c4 == True{} : Bool}}
  +h5 = {(%Equal.sym(Maybe<&2, U32>, Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), Some{p}, er) :
    {I.Mb.is(_, p) == True{} : Bool}; SB.U32.is_eq.refl(p)) : {c5 == True{} : Bool}}
  K.bool.and_i(c1 && c2 && c3 && c4 && c5,
    U32.is_eq(Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))),
    K.bool.and_i(c1 && c2 && c3 && c4, c5,
      K.bool.and_i(c1 && c2 && c3, c4, K.bool.and_i(c1 && c2, c3, K.bool.and_i(c1, c2, h1, em), h3), h4), h5),
    SB.U32.is_eq.refl(Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))))

def cg.res.alloced(r: Maybe<&2, U32>, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +len: U32, +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  +er: {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == r : Maybe<&2, U32>},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    P(Cr.Cir.ended(Cr.Cir.exec.with(fuel, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  P(Cr.Cir.result.alloced(r, fuel, prog, regs, funcs, cells, k, U32.add(Cr.Cir.input.at(k), len), lim, i)):
  match r:
    case None{}:
      po
    case Some{+p}:
      g(k, len, p, lim, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), cg.start(cells, i, m, k, len, p, lim, ek, em, elim, el, er))

def cg.res.sized(nl: Maybe<&2, U32>, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == nl : Maybe<&2, U32>},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    P(Cr.Cir.ended(Cr.Cir.exec.with(fuel, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  P(Cr.Cir.result.sized(nl, fuel, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match nl:
    case None{}:
      po
    case Some{+len}:
      cg.res.alloced(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), fuel, prog, regs, funcs, cells, k, len, lim, i, m,
        P, po, ek, em, elim, el, {==}, g)

def cg.res.memory(ok: Bool, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == ok : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    P(Cr.Cir.ended(Cr.Cir.exec.with(fuel, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  P(Cr.Cir.result.memory(ok, fuel, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match ok:
    case False{}:
      po
    case True{}:
      cg.res.sized(Wa.Wasm.length32(i), fuel, prog, regs, funcs, cells, k, lim, i, m, P, po, ek, em, elim, {==}, g)

def cg.res.on(fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    P(Cr.Cir.ended(Cr.Cir.exec.with(fuel, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  P(Cr.Cir.result.with(fuel, prog, regs, funcs, cells, i, m)):
  cg.res.memory(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m), fuel, prog, regs, funcs, cells,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Wa.Wasm.min(m, 65536), i, m, P, po, {==}, {==}, {==}, g)

def cg.rex.alloced(r: Maybe<&2, U32>, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +len: U32, +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  +er: {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == r : Maybe<&2, U32>},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n:Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n:Nat -> P(Cr.Cir.result.alloced(r, n, prog, regs, funcs, cells, k, U32.add(Cr.Cir.input.at(k), len), lim, i)):
  match r:
    case None{}:
      (0n, po)
    case Some{+p}:
      g(k, len, p, lim, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), cg.start(cells, i, m, k, len, p, lim, ek, em, elim, el, er))

def cg.rex.sized(nl: Maybe<&2, U32>, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == nl : Maybe<&2, U32>},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n:Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n:Nat -> P(Cr.Cir.result.sized(nl, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match nl:
    case None{}:
      (0n, po)
    case Some{+len}:
      cg.rex.alloced(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), prog, regs, funcs, cells, k, len, lim, i, m,
        P, po, ek, em, elim, el, {==}, g)

def cg.rex.memory(ok: Bool, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == ok : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n:Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n:Nat -> P(Cr.Cir.result.memory(ok, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match ok:
    case False{}:
      (0n, po)
    case True{}:
      cg.rex.sized(Wa.Wasm.length32(i), prog, regs, funcs, cells, k, lim, i, m, P, po, ek, em, elim, {==}, g)

def cg.res.ex(prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n:Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n:Nat -> P(Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m)):
  cg.rex.memory(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m), prog, regs, funcs, cells,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Wa.Wasm.min(m, 65536), i, m, P, po, {==}, {==}, {==}, g)

def cg.rok.alloced(r: Maybe<&2, U32>, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +len: U32, +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type,
  sok: {Me.Start.pg(r) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  +er: {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == r : Maybe<&2, U32>},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n:Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n:Nat -> P(Cr.Cir.result.alloced(r, n, prog, regs, funcs, cells, k, U32.add(Cr.Cir.input.at(k), len), lim, i)):
  match r:
    case None{}:
      K.bool.ff(&n:Nat -> P(Wa.Wasm.Outcome.out_of_memory{}), sok)
    case Some{+p}:
      g(k, len, p, lim, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), cg.start(cells, i, m, k, len, p, lim, ek, em, elim, el, er))

def cg.rok.sized(nl: Maybe<&2, U32>, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type,
  sok: {Me.Start.len(nl, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == nl : Maybe<&2, U32>},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n:Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n:Nat -> P(Cr.Cir.result.sized(nl, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match nl:
    case None{}:
      K.bool.ff(&n:Nat -> P(Wa.Wasm.Outcome.out_of_memory{}), sok)
    case Some{+len}:
      cg.rok.alloced(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), prog, regs, funcs, cells, k, len, lim, i, m,
        P, sok, ek, em, elim, el, {==}, g)

def cg.rok.memory(ok: Bool, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type,
  sok: {ok && Me.Start.len(Wa.Wasm.length32(i), k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == ok : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n:Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n:Nat -> P(Cr.Cir.result.memory(ok, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match ok:
    case False{}:
      K.bool.ff(&n:Nat -> P(Wa.Wasm.Outcome.out_of_memory{}), sok)
    case True{}:
      cg.rok.sized(Wa.Wasm.length32(i), prog, regs, funcs, cells, k, lim, i, m, P, sok, ek, em, elim, {==}, g)

def cg.rok.ex(prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  -P: Wa.Wasm.Outcome -> Type, sok: {Me.Start.ok(cells, i, m) == True{} : Bool},
  g: @+k2: U32 -> @+len2: U32 -> @+p2: U32 -> @+lim2: U32 -> @+first2: U32 -> @+s2: {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n:Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n:Nat -> P(Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m)):
  cg.rok.memory(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m), prog, regs, funcs, cells,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Wa.Wasm.min(m, 65536), i, m, P, sok, {==}, {==}, {==}, g)

# Outcome-ending helpers
def CgNt(x: Wa.Wasm.Outcome) -> Type:
  match x:
    case Wa.Wasm.Outcome.trap{}:
      Empty
    case _:
      Unit

def CgNr(x: Wa.Wasm.Outcome) -> Type:
  match x:
    case Wa.Wasm.Outcome.result{_}:
      Empty
    case _:
      Unit

def cg.oc.get(x: Wa.Wasm.Outcome, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case Wa.Wasm.Outcome.result{y}:
      y
    case _:
      d

def cg.oc.inj(+a: List<&2, Word(8n)>, -b: List<&2, Word(8n)>, e: {Wa.Wasm.Outcome.result{a} == Wa.Wasm.Outcome.result{b} : Wa.Wasm.Outcome}) ->
  {a == b : List<&2, Word(8n)>}:
  Equal.cong(Wa.Wasm.Outcome, List<&2, Word(8n)>, x => cg.oc.get(x, a), Wa.Wasm.Outcome.result{a}, Wa.Wasm.Outcome.result{b}, e)

def cg.ended0(-s: U32, -fits: Bool, +out: List<&2, Word(8n)>, e0: {s == 0 : U32}) ->
  {Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out) == Cr.Cir.ended.output(fits, out) : Wa.Wasm.Outcome}:
  %Equal.sym(U32, s, 0, e0) : {Cr.Cir.ended.halt(U32.is_eq(_, 0), U32.is_eq(_, 1), U32.is_eq(_, 2), fits, out) == Cr.Cir.ended.output(fits, out) : Wa.Wasm.Outcome}
  {==}

def cg.ended2(-s: U32, -fits: Bool, +out: List<&2, Word(8n)>, e2: {s == 2 : U32}) ->
  {Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out) == Wa.Wasm.Outcome.no_result{} : Wa.Wasm.Outcome}:
  %Equal.sym(U32, s, 2, e2) : {Cr.Cir.ended.halt(U32.is_eq(_, 0), U32.is_eq(_, 1), U32.is_eq(_, 2), fits, out) == Wa.Wasm.Outcome.no_result{} : Wa.Wasm.Outcome}
  {==}

def cg.output.inj(fits: Bool, +out: List<&2, Word(8n)>, -x: List<&2, Word(8n)>,
  e: {Cr.Cir.ended.output(fits, out) == Wa.Wasm.Outcome.result{x} : Wa.Wasm.Outcome}) ->
  {List.reverse(&2, Word(8n), out) == x : List<&2, Word(8n)>}:
  match fits:
    case True{}:
      cg.oc.inj(List.reverse(&2, Word(8n), out), x, e)
    case False{}:
      Empty.absurd({List.reverse(&2, Word(8n), out) == x : List<&2, Word(8n)>}, (%e : CgNr(_); Unit{}))

def cg.fits0(-s: U32, +F: Bool, e0: {s == 0 : U32}, hf: {Bool.or(Bool.not(U32.is_eq(s, 0)), F) == True{} : Bool}) -> {F == True{} : Bool}:
  (%e0 : {Bool.or(Bool.not(U32.is_eq(_, 0)), F) == True{} : Bool}; hf)

def cg.safe.end(o: Cr.Cir.Out, -ds: List<&2, Bk.Def>, -t: Bk.Term,
  h: CgPs(o, q => st2 => CgHE(ds, t, q, st2)), hf: {Me.Fits.halt(o) == True{} : Bool}) ->
  {Cr.Cir.ended(o) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  match o:
    case Cr.Cir.Out.next{_}:
      e => (%e : CgNt(_); Unit{})
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd({Wa.Wasm.Outcome.trap{} != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}, h)
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{_, _, _, +nx, _, _, +pg, _, _, +out, +outn}}:
      match h:
        case Inl{y}:
          (+e0, _) = y
          +fits = Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)
          %Equal.sym(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
            Cr.Cir.ended.output(fits, out), cg.ended0(s, fits, out, e0)) : {_ != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
          %Equal.sym(Bool, fits, True{}, cg.fits0(s, fits, e0, hf)) : {Cr.Cir.ended.output(_, out) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
          e => (%e : CgNt(_); Unit{})
        case Inr{e2}:
          +fits = Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)
          %Equal.sym(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
            Wa.Wasm.Outcome.no_result{}, cg.ended2(s, fits, out, e2)) : {_ != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
          e => (%e : CgNt(_); Unit{})
    case Cr.Cir.Out.out_of_memory{}:
      e => (%e : CgNt(_); Unit{})
    case Cr.Cir.Out.trap{}:
      Empty.absurd({Wa.Wasm.Outcome.trap{} != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}, h)
    case Cr.Cir.Out.not_done{}:
      e => (%e : CgNt(_); Unit{})

def cg.sound.go(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, -s: U32, +out: List<&2, Word(8n)>,
  r: Sigma<&2, &2, Nat, CgHE.res(ds, Pg.Program.start(i), out)>, +fits: Bool, e0: {s == 0 : U32},
  e: {Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out) == Wa.Wasm.Outcome.result{x} : Wa.Wasm.Outcome}) ->
  &k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case Tuple{+n, en}:
      +rx = cg.output.inj(fits, out, x, Equal.trans(Wa.Wasm.Outcome, Cr.Cir.ended.output(fits, out),
        Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out), Wa.Wasm.Outcome.result{x},
        Equal.sym(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
          Cr.Cir.ended.output(fits, out), cg.ended0(s, fits, out, e0)), e))
      (n, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))),
        Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})), Some{x},
        Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})),
          Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))), cg.cs.eval(ds, i, n)),
        (%rx : {Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; en)))

def cg.sound.end(o: Cr.Cir.Out, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>,
  h: CgPs(o, q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)),
  e: {Cr.Cir.ended(o) == Wa.Wasm.Outcome.result{x} : Wa.Wasm.Outcome}) ->
  &k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}:
  match o:
    case Cr.Cir.Out.next{_}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
        (%e : CgNr(_); Unit{}))
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{_, _, _, +nx, _, _, +pg, _, _, +out, +outn}}:
      match h:
        case Inl{y}:
          (+e0, r) = y
          cg.sound.go(ds, i, x, s, out, r, Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn), e0, e)
        case Inr{e2}:
          +fits = Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)
          Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
            (%Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.no_result{},
              Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out), Wa.Wasm.Outcome.result{x},
              Equal.sym(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
                Wa.Wasm.Outcome.no_result{}, cg.ended2(s, fits, out, e2)), e) : CgNr(_); Unit{}))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
        (%e : CgNr(_); Unit{}))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
        (%e : CgNr(_); Unit{}))

def cg.halt.res(+s: U32, +nx: U32, +pg: U32, +outn: U32, +out: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +e0: {s == 0 : U32},
  eo: {List.reverse(&2, Word(8n), out) == o : List<&2, Word(8n)>},
  hf: {Bool.or(Bool.not(U32.is_eq(s, 0)), Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)) == True{} : Bool}) ->
  {Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn), out) ==
    Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  +fits = Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)
  Equal.trans(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
    Cr.Cir.ended.output(fits, out), Wa.Wasm.Outcome.result{o}, cg.ended0(s, fits, out, e0),
    (%Equal.sym(Bool, fits, True{}, cg.fits0(s, fits, e0, hf)) : {Cr.Cir.ended.output(_, out) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome};
      Equal.cong(List<&2, Word(8n)>, Wa.Wasm.Outcome, y => Wa.Wasm.Outcome.result{y}, List.reverse(&2, Word(8n), out), o, eo)))

def cg.good.end(+o: List<&2, Word(8n)>, r: Cr.Cir.Out, g: CgGood(False{}, o, r), hf: {Me.Fits.halt(r) == True{} : Bool}) ->
  Or({Cr.Cir.ended(r) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, {Cr.Cir.ended(r) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match r:
    case Cr.Cir.Out.next{_}:
      Empty.absurd(Or({Wa.Wasm.Outcome.no_result{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.Outcome.no_result{} == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), g)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Or({Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), g)
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{_, _, _, +nx, _, _, +pg, _, _, +out, +outn}}:
      match g:
        case Tuple{+e0, eo}:
          Inl{cg.halt.res(s, nx, pg, outn, out, o, e0, eo, hf)}
    case Cr.Cir.Out.out_of_memory{}:
      Inr{{==}}
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Or({Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), g)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Or({Wa.Wasm.Outcome.not_done{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.Outcome.not_done{} == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), g)

def cg.good.res(+o: List<&2, Word(8n)>, r: Cr.Cir.Out, g: CgGood(True{}, o, r), hf: {Me.Fits.halt(r) == True{} : Bool}) ->
  {Cr.Cir.ended(r) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match r:
    case Cr.Cir.Out.next{_}:
      Empty.absurd({Wa.Wasm.Outcome.no_result{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd({Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{_, _, _, +nx, _, _, +pg, _, _, +out, +outn}}:
      match g:
        case Tuple{+e0, eo}:
          cg.halt.res(s, nx, pg, outn, out, o, e0, eo, hf)
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd({Wa.Wasm.Outcome.out_of_memory{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)
    case Cr.Cir.Out.trap{}:
      Empty.absurd({Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd({Wa.Wasm.Outcome.not_done{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)

# Splitting CgResult(n, r, i, m) into polymorphic (funcs, cells) with zero unfolding
def cg.res.split(
  +n: Nat, r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32,
  -P: Wa.Wasm.Outcome -> Type,
  h: @+funcs:List<&2, Cr.Cir.Func> -> @+cells:List<&2, Cr.Cir.Cell> ->
    @+ef: {CgS.Result.funcs(r) == funcs : List<&2, Cr.Cir.Func>} ->
    @+ec: {CgS.Result.cells(r) == cells : List<&2, Cr.Cir.Cell>} ->
    P(Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, i, m))
) -> P(CgResult(n, r, i, m)):
  match r:
    case Cg.Cg.Result{+funcs, +cells}:
      h(funcs, cells, {==}, {==})

def cg.res.split.ex(
  r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32,
  -P: Wa.Wasm.Outcome -> Type,
  h: @+funcs:List<&2, Cr.Cir.Func> -> @+cells:List<&2, Cr.Cir.Cell> ->
    @+ef: {CgS.Result.funcs(r) == funcs : List<&2, Cr.Cir.Func>} ->
    @+ec: {CgS.Result.cells(r) == cells : List<&2, Cr.Cir.Cell>} ->
    &n:Nat -> P(Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, i, m))
) -> &n:Nat -> P(CgResult(n, r, i, m)):
  match r:
    case Cg.Cg.Result{+funcs, +cells}:
      h(funcs, cells, {==}, {==})

def cg.comp.wrap(
  +ds: List<&2, Bk.Def>, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +ef: {CgFuncs(ds) == funcs : List<&2, Cr.Cir.Func>},
  +ec: {CgCells(ds) == cells : List<&2, Cr.Cir.Cell>},
  g: &n:Nat -> CgGood(False{}, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)))
) -> &n:Nat -> Or({Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i))) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i))) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match g:
    case Tuple{+n, g0}:
      g1 = {(%ef : CgGood(False{}, o, Cr.Cir.exec.with(n, _, Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))); g0) :
        CgGood(False{}, o, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)))}
      g2 = {(%ec : CgGood(False{}, o, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(_, first, k, pg, lim, i))); g1) :
        CgGood(False{}, o, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i)))}
      (n, cg.good.end(o, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i)), g2,
        Me.code.fits.with(n, funcs, cells, first, k, pg, lim, i)))

def cg.memo.wrap(
  +ds: List<&2, Bk.Def>, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +ef: {CgFuncs(ds) == funcs : List<&2, Cr.Cir.Func>},
  +ec: {CgCells(ds) == cells : List<&2, Cr.Cir.Cell>},
  g: &n:Nat -> CgGood(True{}, o, Cr.Cir.exec.with(n, CgFuncs(ds), Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)))
) -> &n:Nat -> {Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i))) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match g:
    case Tuple{+n, g0}:
      g1 = {(%ef : CgGood(True{}, o, Cr.Cir.exec.with(n, _, Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i))); g0) :
        CgGood(True{}, o, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)))}
      g2 = {(%ec : CgGood(True{}, o, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(_, first, k, pg, lim, i))); g1) :
        CgGood(True{}, o, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i)))}
      (n, cg.good.res(o, Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i)), g2,
        Me.code.fits.with(n, funcs, cells, first, k, pg, lim, i)))

# Top-level Layer B/C exports (matching src/Compiler/proof.bend 1-to-1)
# ---------------------------------------------------------------------

def cg.safe.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {CgResult(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  cg.res.split(n, Cg.Cg.compile(ds), i, m, x => {x != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
    +funcs => +cells => +ef => +ec =>
      cg.res.on(n, Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, i, m, x => {x != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
        e => (%e : CgNt(_); Unit{}),
        +k => +len => +pg => +lim => +first => +s => (
          +s0 = {(%Equal.sym(List<&2, Cr.Cir.Cell>, CgCells(ds), cells, cg.ec(ds, cells, ec)) : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s) :
            {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}}
          hp0 = cg.run.post(n, p, ds, i, m, k, len, pg, lim, first, rd, small, s0)
          hp1 = {(%cg.ef(ds, funcs, ef) : CgPs(Cr.Cir.exec.with(n, _, Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)),
            q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)); hp0) :
            CgPs(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)),
              q => st2 => CgHE(ds, Pg.Program.start(i), q, st2))}
          hp = {(%cg.ec(ds, cells, ec) : CgPs(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(_, first, k, pg, lim, i)),
            q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)); hp1) :
            CgPs(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i)),
              q => st2 => CgHE(ds, Pg.Program.start(i), q, st2))}
          cg.safe.end(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i)),
            ds, Pg.Program.start(i), hp, Me.code.fits.with(n, funcs, cells, first, k, pg, lim, i)))))

def cg.sound.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {CgResult(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  cg.res.split(n, Cg.Cg.compile(ds), i, m,
    x => {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} ->
      &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
    +funcs => +cells => +ef => +ec =>
      cg.res.on(n, Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, i, m,
        x => {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} ->
          &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
        e2 => Empty.absurd(&k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
          (%e2 : CgNr(_); Unit{})),
        +k => +len => +pg => +lim => +first => +s => e2 => (
          +s0 = {(%Equal.sym(List<&2, Cr.Cir.Cell>, CgCells(ds), cells, cg.ec(ds, cells, ec)) : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s) :
            {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}}
          hp0 = cg.run.post(n, p, ds, i, m, k, len, pg, lim, first, rd, small, s0)
          hp1 = {(%cg.ef(ds, funcs, ef) : CgPs(Cr.Cir.exec.with(n, _, Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)),
            q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)); hp0) :
            CgPs(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(CgCells(ds), first, k, pg, lim, i)),
              q => st2 => CgHE(ds, Pg.Program.start(i), q, st2))}
          hp = {(%cg.ec(ds, cells, ec) : CgPs(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(_, first, k, pg, lim, i)),
            q => st2 => CgHE(ds, Pg.Program.start(i), q, st2)); hp1) :
            CgPs(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i)),
              q => st2 => CgHE(ds, Pg.Program.start(i), q, st2))}
          cg.sound.end(Cr.Cir.exec.with(n, funcs, Mc.Mach.code(), CgSt0(cells, first, k, pg, lim, i)), ds, i, o, hp, e2))), e)

def cg.complete.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +kk: Nat, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> &n:Nat -> Or({CgResult(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {CgResult(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  cg.res.split.ex(Cg.Cg.compile(ds), i, m,
    x => Or({x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, {x == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}),
    +funcs => +cells => +ef => +ec =>
      cg.res.ex(Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, i, m,
        x => Or({x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, {x == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}),
        Inr{{==}},
        +k => +len => +pg => +lim => +first => +s => (
          +s0 = {(%Equal.sym(List<&2, Cr.Cir.Cell>, CgCells(ds), cells, cg.ec(ds, cells, ec)) : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s) :
            {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}}
          cg.comp.wrap(ds, funcs, cells, i, o, k, pg, lim, first, cg.ef(ds, funcs, ef), cg.ec(ds, cells, ec),
            cg.run.done(kk, p, ds, i, m, o, k, len, pg, lim, first, rd, small, s0, e)))))

def cg.memory.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +kk: Nat, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +big: {Nat.is_le(Pg.Program.need(p, i, kk), Pg.Program.memory(m)) == True{} : Bool}
) -> &n:Nat -> {CgResult(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  cg.res.split.ex(Cg.Cg.compile(ds), i, m, x => {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    +funcs => +cells => +ef => +ec =>
      cg.rok.ex(Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, i, m, x => {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        (%cg.ec(ds, cells, ec) : {Me.Start.ok(_, i, m) == True{} : Bool}; cg.start.ok(p, ds, i, m, kk, rd, big)),
        +k => +len => +pg => +lim => +first => +s => (
          +s0 = {(%Equal.sym(List<&2, Cr.Cir.Cell>, CgCells(ds), cells, cg.ec(ds, cells, ec)) : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s) :
            {I.Start(CgCells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}}
          cg.memo.wrap(ds, funcs, cells, i, o, k, pg, lim, first, cg.ef(ds, funcs, ef), cg.ec(ds, cells, ec),
            cg.run.mem(kk, p, ds, i, m, o, k, len, pg, lim, first, rd, small, s0, e, big)))))
