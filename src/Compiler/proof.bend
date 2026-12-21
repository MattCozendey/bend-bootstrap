# compiler: the proofs of the laws of README 2.5
# ================================================
#
# The laws of spec.bend follow from two layers for the compiled module
# Cg.compile(ds) = Cg.Result{funcs, cells, names}:
#
#   A (translation, Cir/runs_as_cir.bend + Cir/halt.bend): the module that
#     Compiler.module.cg makes of Cg.compile(ds) runs in the Bend version of
#     WASM as Cir.result.with says, for any book of fewer than 2^26 bytes,
#     when Cir.result.with never traps, on an engine that grants each grow
#     within its pages; on any other engine, it gives the same or runs out
#     of memory, in one fuel for all of the engine's answers; it is in the
#     subset; and a module whose program halts at once gives no result, and
#     is in the subset.
#   B (machine + codegen, Machine/runs_as_eval.bend + Codegen/sem_*): from
#     Cg.compile(ds), Mach.code with Cg's funcs and cells never traps, and
#     it gives what Eval gives, or runs out of memory; with the memory of
#     README 3.1, it gives it.

import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Wasm/i32/impl.bend as Wa
import ../Wasm/impl.bend as Wn
import ../Wasm/spec.bend as WS
import ../Wasm/proofs/simulation.bend as WSP
import ./Cir/grants.bend as Gr
import ./Cir/refusals.bend as Rf
import ./Cir/frames.bend as FR
import ./Cir/frames_cg.bend as FCG
import ./Codegen/round.bend as CRd
import ./Codegen/spec.bend as CgS
import ../Program/impl.bend as Pg
import ./Cir/impl.bend as Cr
import ./Machine/impl.bend as Mc
import ./Codegen/impl.bend as Cg
import ./impl.bend as C
import ./spec.bend as S
import ./need_big.bend as PN
import ./img_small.bend as PI
import ./Cir/halt.bend as H
import ./Cir/runs_as_cir.bend as R
import ./Codegen/runs_as_eval.bend as CgR
import ./Machine/moves/round.bend as Round
import ./Cir/module_round_trip.bend as MO
import ./Cir/simulation_run_start.bend as SRS

# the image of a book of fewer than 2^26 bytes has fewer than 2^26 cells
def img.small(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {Nat.is_lt(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864)) == True{} : Bool}:
  PI.img.small.nat(p, ds, rd, small)

# a book of 2^26 bytes or more needs more memory than a module can have
def need.big(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +m: U32,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == False{} : Bool},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory32(m)) == True{} : Bool}
) -> Empty:
  PN.need.big.proof(p, ds, i, n, m, rd, small, big)

# Layer A obligations (proved in Cir/runs_as_cir.bend)
# ----------------------------------------------------

def cg_wasm.sound(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  e: {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  R.cg_wasm.sound(f, p, ds, i, m, gs, o, rd, small, safe, e)

def cg_wasm.result(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> ->
  Or({Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  R.cg_wasm.result(n, p, ds, i, m, o, rd, small, e)

def cg_wasm.oom(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> ->
  {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  R.cg_wasm.oom(n, p, ds, i, m, rd, small, e)

def cg_wasm.result.all(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  R.cg_wasm.result.all(n, p, ds, i, m, o, rd, small, e)

def cg_wasm.in_subset(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +gs: List<&2, Bool>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
) -> {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, gs}) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  R.cg_wasm.in_subset(f, p, ds, i, m, gs, rd, small, safe)

# Layer B obligations (wired to Codegen/runs_as_eval.bend)
# --------------------------------------------------------

def cg.result.eq(+n: Nat, r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32) ->
  {CgR.CgResult(n, r, i, m) == R.cg.result(n, r, i, m) : Wa.Wasm.Outcome}:
  match r:
    case Cg.Cg.Result{_, _, _}:
      {==}

def cg.safe(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  CgR.cg.eq.bang(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds},
    {R.cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}, rd)(+rd2 =>
    CgR.cg.eq.bang(Bool, Mc.Img.small(p, 0), True{},
      {R.cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}, small)(+sm2 =>
      %cg.result.eq(n, Cg.Cg.compile(ds), i, m) : {_ != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
      CgR.cg.safe.proof(p, ds, i, m, n, rd2, sm2)))

def cg.sound(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  CgR.cg.eq.bang(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds},
    &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, rd)(+rd2 =>
    CgR.cg.eq.bang(Bool, Mc.Img.small(p, 0), True{},
      &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, small)(+sm2 =>
      CgR.cg.sound.proof(p, ds, i, m, n, o, rd2, sm2,
        Equal.trans(Wa.Wasm.Outcome, CgR.CgResult(n, Cg.Cg.compile(ds), i, m), R.cg.result(n, Cg.Cg.compile(ds), i, m),
          Wa.Wasm.Outcome.result{o}, cg.result.eq(n, Cg.Cg.compile(ds), i, m), e))))

def cg.complete.rw(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &n:Nat -> Or({CgR.CgResult(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {CgR.CgResult(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})
) -> &n:Nat -> Or({R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+n, c) = s
  match c:
    case Inl{a}:
      (n, Inl{(%cg.result.eq(n, Cg.Cg.compile(ds), i, m) : {_ == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; a)})
    case Inr{b}:
      (n, Inr{(%cg.result.eq(n, Cg.Cg.compile(ds), i, m) : {_ == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}; b)})

def cg.complete(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: Nat,
  +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> &n:Nat -> Or({R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  CgR.cg.eq.bang(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds},
    &n:Nat -> Or({R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
      {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), rd)(+rd2 =>
    CgR.cg.eq.bang(Bool, Mc.Img.small(p, 0), True{},
      &n:Nat -> Or({R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), small)(+sm2 =>
      CgR.cg.eq.bang(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))), Some{o},
        &n:Nat -> Or({R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
          {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), e)(+e2 =>
        cg.complete.rw(ds, i, m, o, CgR.cg.complete.proof(p, ds, i, m, k, o, rd2, sm2, e2)))))

def cg.memory.rw(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &n:Nat -> {CgR.CgResult(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+n, a) = s
  (n, (%cg.result.eq(n, Cg.Cg.compile(ds), i, m) : {_ == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; a))

def cg.memory(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: Nat,
  +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, k), Pg.Program.memory32(m)) == True{} : Bool}
) -> &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  CgR.cg.eq.bang(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds},
    &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, rd)(+rd2 =>
    CgR.cg.eq.bang(Bool, Mc.Img.small(p, 0), True{},
      &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, small)(+sm2 =>
      CgR.cg.eq.bang(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))), Some{o},
        &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, e)(+e2 =>
        CgR.cg.eq.bang(Bool, Nat.is_le(Pg.Program.need(p, i, k), Pg.Program.memory32(m)), True{},
          &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, big)(+big2 =>
          cg.memory.rw(ds, i, m, o, CgR.cg.memory.proof(p, ds, i, m, k, o, rd2, sm2, e2, big2))))))

# The laws
# --------
#
# Each law goes by the cases of Compiler.compile: a book of 2^26 bytes or
# more, a book that Book.read cannot read, and a book that it reads.

def gives.read.at(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +k: Nat,
  er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  ek: {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, er) : {Pg.Program.gives.of(_, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  ek

# what a program gives after k steps, once its book is read
def gives.read(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  s: &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> &k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  (+k, ek) = s
  (k, gives.read.at(p, ds, i, o, k, er, ek))

# the compiler's module of a book of 2^26 bytes or more is the module that
# halts with 1
def compile.big(-r: Maybe<List<&2, Bk.Def>>) ->
  {C.Compiler.compile.of(False{}, r) == C.Compiler.halt(1) : List<&2, Word(8n)>}:
  {==}

# the compiler's module of a book of fewer than 2^26 bytes that Book.read
# cannot read is the module that halts with 2
def compile.unread() ->
  {C.Compiler.compile.of(True{}, None{}) == C.Compiler.halt(2) : List<&2, Word(8n)>}:
  {==}

# the compiler's module of a book that it reads, and of fewer than 2^26
# bytes, is the Codegen module of its compiled defs (kept under module.cg so
# no check unfolds Mach.code or Wasm.encode)
def compile.cg(+ds: List<&2, Bk.Def>) ->
  {C.Compiler.compile.of(True{}, Some{ds}) == C.Compiler.module.cg(Cg.Cg.compile(ds)) : List<&2, Word(8n)>}:
  {==}

# no_wrong_result, for a book that Book.read reads: its module's result is,
# by A, one that Cir gives, and so, by B, one that Eval gives
def nwr.machine(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +es: {Mc.Img.small(p, 0) == True{} : Bool},
  s: &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  (+n, en) = s
  gives.read(p, ds, i, o, er, cg.sound(p, ds, i, m, n, o, er, es, en))

def nwr.of(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>, small: Bool,
  r: Maybe<List<&2, Bk.Def>>) ->
  {Mc.Img.small(p, 0) == small : Bool} -> {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>} ->
  {Gr.Wasm.run(f, C.Compiler.compile.of(small, r), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} ->
  &k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match small r:
    case False{} _:
      es => er => e => Empty.absurd(&k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
        H.halt.no_result.proof(f, 1, i, Gr.Wasm.Engine{m, gs}, o, {==},
          (%compile.big(r) : {Gr.Wasm.run(f, _, i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e)))
    case True{} None{}:
      es => er => e => Empty.absurd(&k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
        H.halt.no_result.proof(f, 2, i, Gr.Wasm.Engine{m, gs}, o, {==},
          (%compile.unread() : {Gr.Wasm.run(f, _, i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e)))
    case True{} Some{+ds}:
      +es => +er => e => nwr.machine(p, ds, i, m, o, er, es,
        cg_wasm.sound(f, p, ds, i, m, gs, o, er, es, x => cg.safe(p, ds, i, m, x, er, es),
          (%compile.cg(ds) : {Gr.Wasm.run(f, _, i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e)))

# no_wrong_result, by the parts of the engine
def nwr.eng(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, eng: Gr.Wasm.Engine, +o: List<&2, Word(8n)>) ->
  {Gr.Wasm.run(f, C.Compiler.compile(p), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} -> &k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match eng:
    case Gr.Wasm.Engine{+m, +gs}:
      e => nwr.of(f, p, i, m, gs, o, Mc.Img.small(p, 0), Bk.Book.read(p))({==}, {==}, e)

# an outcome that is a result; one that is unsupported
def is.result(x: Wa.Wasm.Outcome) -> Type:
  match x:
    case Wa.Wasm.Outcome.result{_}:
      Unit
    case _:
      Empty

def is.unsupported(x: Wa.Wasm.Outcome) -> Type:
  match x:
    case Wa.Wasm.Outcome.unsupported{}:
      Unit
    case _:
      Empty

# a result of a run on any engine is the granting run's (Rf.run.refusals)
def rf.result(+x: Wa.Wasm.Outcome, +y: Wa.Wasm.Outcome, +o: List<&2, Word(8n)>, t: Rf.RF(x, y),
  e: {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) -> {y == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match t:
    case Inl{q}:
      Equal.trans(Wa.Wasm.Outcome, y, x, Wa.Wasm.Outcome.result{o}, Equal.sym(Wa.Wasm.Outcome, x, y, q), e)
    case Inr{Inl{q}}:
      Empty.absurd({y == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        (%Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.result{o}, x, Wa.Wasm.Outcome.out_of_stack{},
          Equal.sym(Wa.Wasm.Outcome, x, Wa.Wasm.Outcome.result{o}, e), q) : is.result(_); Unit{}))
    case Inr{Inr{q}}:
      Empty.absurd({y == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        (%Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.result{o}, x, Wa.Wasm.Outcome.refused{},
          Equal.sym(Wa.Wasm.Outcome, x, Wa.Wasm.Outcome.result{o}, e), q) : is.result(_); Unit{}))

# a run on any engine that is unsupported is so on the granting engine
def rf.unsupported(+x: Wa.Wasm.Outcome, +y: Wa.Wasm.Outcome, t: Rf.RF(x, y),
  e: {x == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> {y == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  match t:
    case Inl{q}:
      Equal.trans(Wa.Wasm.Outcome, y, x, Wa.Wasm.Outcome.unsupported{}, Equal.sym(Wa.Wasm.Outcome, x, y, q), e)
    case Inr{Inl{q}}:
      Empty.absurd({y == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
        (%Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.unsupported{}, x, Wa.Wasm.Outcome.out_of_stack{},
          Equal.sym(Wa.Wasm.Outcome, x, Wa.Wasm.Outcome.unsupported{}, e), q) : is.unsupported(_); Unit{}))
    case Inr{Inr{q}}:
      Empty.absurd({y == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
        (%Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.unsupported{}, x, Wa.Wasm.Outcome.refused{},
          Equal.sym(Wa.Wasm.Outcome, x, Wa.Wasm.Outcome.unsupported{}, e), q) : is.unsupported(_); Unit{}))

# the result or out of memory of the granting run is, on any engine, the
# result, out of memory, out of stack or refused
def rf.or(+x: Wa.Wasm.Outcome, +y: Wa.Wasm.Outcome, +o: List<&2, Word(8n)>, t: Rf.RF(x, y),
  q: Or({y == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, {y == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  Or({x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, Or({x == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome},
    Or({x == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome}, {x == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}))):
  match t:
    case Inl{e}:
      match q:
        case Inl{r}:
          Inl{Equal.trans(Wa.Wasm.Outcome, x, y, Wa.Wasm.Outcome.result{o}, e, r)}
        case Inr{r}:
          Inr{Inl{Equal.trans(Wa.Wasm.Outcome, x, y, Wa.Wasm.Outcome.out_of_memory{}, e, r)}}
    case Inr{Inl{s}}:
      Inr{Inr{Inl{s}}}
    case Inr{Inr{s}}:
      Inr{Inr{Inr{s}}}

# no_wrong_result, on any engine
def nwr.any(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, eng: Wa.Wasm.Engine, +o: List<&2, Word(8n)>) ->
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} ->
  &k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match eng:
    case Wa.Wasm.Engine{+m, +gs, +a, +cs}:
      e => nwr.eng(f, p, i, Gr.Wasm.Engine{m, gs}, o)(
        rf.result(Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}),
          Gr.Wasm.run(f, C.Compiler.compile(p), i, Gr.Wasm.Engine{m, gs}), o,
          Rf.run.refusals(f, C.Compiler.compile(p), i, m, gs, a, cs), e))

# Some and None differ: a motive that is Empty at None
def maybe.none(x: Maybe<&2, List<&2, Word(8n)>>) -> Type:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

# Eval gives no result from a book that Book.read cannot read
def gives.none(-o: List<&2, Word(8n)>, e: {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, None{}, Some{o}, e) : maybe.none(_)
  Unit{}

# the Codegen module of a book that the compiler reads is its module
def run.cg(+f: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +eng: Gr.Wasm.Engine, +x: Wa.Wasm.Outcome,
  ef: {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, eng) == x : Wa.Wasm.Outcome}) ->
  {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, eng) == x : Wa.Wasm.Outcome}:
  %Equal.sym(List<&2, Word(8n)>, C.Compiler.compile.of(True{}, Some{ds}), C.Compiler.module.cg(Cg.Cg.compile(ds)),
    compile.cg(ds)) : {Gr.Wasm.run(f, _, i, eng) == x : Wa.Wasm.Outcome}
  ef

# no_other_failure, for a book that the compiler reads: the module's outcome
# is the compiled machine's
def nof.or(+f: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +eng: Gr.Wasm.Engine, +o: List<&2, Word(8n)>,
  c: Or({Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, eng) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  Or({Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, eng) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match c:
    case Inl{a}:
      Inl{run.cg(f, ds, i, eng, Wa.Wasm.Outcome.result{o}, a)}
    case Inr{b}:
      Inr{run.cg(f, ds, i, eng, Wa.Wasm.Outcome.out_of_memory{}, b)}

def nof.result(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, q) = s
  (f, gs => nof.or(f, ds, i, Gr.Wasm.Engine{m, gs}, o, q(gs)))

def nof.oom(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, -o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, ef) = s
  (f, gs => Inr{run.cg(f, ds, i, Gr.Wasm.Engine{m, gs}, Wa.Wasm.Outcome.out_of_memory{}, ef(gs))})

# by B, the compiled machine gives the result or runs out of memory, and so,
# by A, does its module, in one fuel for all of the engine's answers
def nof.machine(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +es: {Mc.Img.small(p, 0) == True{} : Bool},
  s: &n:Nat -> Or({R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+n, c) = s
  match c:
    case Inl{a}:
      nof.result(ds, i, m, o, cg_wasm.result(n, p, ds, i, m, o, er, es, a))
    case Inr{b}:
      nof.oom(ds, i, m, o, cg_wasm.oom(n, p, ds, i, m, er, es, b))

# a module that halts with 1 runs out of memory
def nof.halt(+i: List<&2, Word(8n)>, +m: U32, -o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> {Gr.Wasm.run(f, C.Compiler.halt(1), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, C.Compiler.halt(1), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.halt(1), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, ef) = s
  (f, gs => Inr{ef(gs)})

def nof.of(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32, small: Bool,
  r: Maybe<List<&2, Bk.Def>>) ->
  {Mc.Img.small(p, 0) == small : Bool} -> {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>} ->
  {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, C.Compiler.compile.of(small, r), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.compile.of(small, r), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match small r:
    case False{} _:
      es => er => e => (%Equal.sym(List<&2, Word(8n)>, C.Compiler.compile.of(False{}, r), C.Compiler.halt(1), compile.big(r)) :
        &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, _, i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, _, i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome});
        nof.halt(i, m, o, H.halt.oom.proof(i, m)))
    case True{} None{}:
      es => er => e => Empty.absurd(
        &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, C.Compiler.compile.of(True{}, None{}), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, None{}), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}),
        gives.none(o, e))
    case True{} Some{+ds}:
      +es => +er => e => nof.machine(p, ds, i, m, o, er, es, cg.complete(p, ds, i, m, n, o, er, es, e))

# no_other_failure, on any engine, in the fuel of the granting run
def nof.any(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> Or({Gr.Wasm.run(f, C.Compiler.compile(p), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Gr.Wasm.run(f, C.Compiler.compile(p), i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> ->
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome},
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}) == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome},
      {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}) == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}))):
  (+f, q) = s
  (f, gs => a => cs => rf.or(Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}),
    Gr.Wasm.run(f, C.Compiler.compile(p), i, Gr.Wasm.Engine{m, gs}), o,
    Rf.run.refusals(f, C.Compiler.compile(p), i, m, gs, a, cs), q(gs)))

# no_other_failure, of the old model
def old.no_other_failure(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32,
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> ->
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome},
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}) == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome},
      {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}) == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}))):
  nof.any(p, i, m, o, nof.of(p, i, n, o, m, Mc.Img.small(p, 0), Bk.Book.read(p))({==}, {==}, e))

# enough_memory: a book of 2^26 bytes or more that Book.read reads asks more
# memory than a module can have; for one that the compiler reads, B then A
def em.result(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> {Gr.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f, ef) = s
  (f, run.cg(f, ds, i, Gr.Wasm.Engine{m, []}, Wa.Wasm.Outcome.result{o}, ef))

def em.machine(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +es: {Mc.Img.small(p, 0) == True{} : Bool},
  s: &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+n, en) = s
  em.result(ds, i, m, o, cg_wasm.result.all(n, p, ds, i, m, o, er, es, en))

def em.of(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32, small: Bool,
  r: Maybe<List<&2, Bk.Def>>) ->
  {Mc.Img.small(p, 0) == small : Bool} -> {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>} ->
  {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
  {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory32(m)) == True{} : Bool} ->
  &f:Nat -> {Gr.Wasm.run(f, C.Compiler.compile.of(small, r), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match small r:
    case False{} None{}:
      es => er => e => big => Empty.absurd(
        &f:Nat -> {Gr.Wasm.run(f, C.Compiler.compile.of(False{}, None{}), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        gives.none(o, e))
    case False{} Some{+ds}:
      es => er => e => big => Empty.absurd(
        &f:Nat -> {Gr.Wasm.run(f, C.Compiler.compile.of(False{}, Some{ds}), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        need.big(p, ds, i, n, m, er, es, big))
    case True{} None{}:
      es => er => e => big => Empty.absurd(
        &f:Nat -> {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, None{}), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        gives.none(o, e))
    case True{} Some{+ds}:
      +es => +er => e => big => em.machine(p, ds, i, m, o, er, es,
        cg.memory(p, ds, i, m, n, o, er, es, e, big))

# the module of a book that the compiler reads fits the frames table of its
# functions, its host's within Compiler.depth() frames (FCG.cg.hosts)
def em.hosts(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +es: {Mc.Img.small(p, 0) == True{} : Bool}) ->
  PN.T(FR.hosts.of(FCG.cg.tb(FCG.cg.fl(FCG.acc.final(ds))), Wa.Wasm.decode.module(C.Compiler.compile.of(True{}, Some{ds})), C.Compiler.depth())):
  %Equal.sym(List<&2, Word(8n)>, C.Compiler.compile.of(True{}, Some{ds}), C.Compiler.module.cg(Cg.Cg.compile(ds)), compile.cg(ds)) :
    PN.T(FR.hosts.of(FCG.cg.tb(FCG.cg.fl(FCG.acc.final(ds))), Wa.Wasm.decode.module(_), C.Compiler.depth()))
  %Equal.sym(Maybe<&2, Wa.Wasm.Module>,
      Wa.Wasm.decode.module(C.Compiler.module.cg(Cg.Cg.compile(ds))),
      Some{Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)))},
      R.u.cg.mod.decode(Cg.Cg.compile(ds), CRd.cg.round(p, ds, er, es))) :
    PN.T(FR.hosts.of(FCG.cg.tb(FCG.cg.fl(FCG.acc.final(ds))), _, C.Compiler.depth()))
  FCG.cg.hosts(ds)

# enough_memory, for a book that the compiler reads: the granting run's
# result, which an engine that holds Program.frames() >= Compiler.depth()
# frames at each call gives too (FR.run.frames)
def em2.cg(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +es: {Mc.Img.small(p, 0) == True{} : Bool},
  s: &f:Nat -> {Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+cs:List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> {Wa.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Wa.Wasm.Engine{m, [], True{}, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f, ef) = s
  (f, cs => hc => Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Wa.Wasm.Engine{m, [], True{}, cs}),
    Gr.Wasm.run(f, C.Compiler.compile.of(True{}, Some{ds}), i, Gr.Wasm.Engine{m, []}), Wa.Wasm.Outcome.result{o},
    FR.run.frames(f, C.Compiler.compile.of(True{}, Some{ds}), i, m, [], cs, FCG.cg.tb(FCG.cg.fl(FCG.acc.final(ds))), C.Compiler.depth(), em.hosts(p, ds, er, es),
      FR.holds.mono(cs, Pg.Program.frames(), C.Compiler.depth(), Unit{}, PN.toT(Wa.Wasm.holds(cs, Pg.Program.frames()), hc))),
    ef))

def em2.of(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32, small: Bool,
  r: Maybe<List<&2, Bk.Def>>) ->
  {Mc.Img.small(p, 0) == small : Bool} -> {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>} ->
  {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
  {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory32(m)) == True{} : Bool} ->
  &f:Nat -> @+cs:List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> {Wa.Wasm.run(f, C.Compiler.compile.of(small, r), i, Wa.Wasm.Engine{m, [], True{}, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match small r:
    case False{} None{}:
      es => er => e => big => Empty.absurd(&f:Nat -> @+cs:List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> {Wa.Wasm.run(f, C.Compiler.compile.of(False{}, None{}), i, Wa.Wasm.Engine{m, [], True{}, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, gives.none(o, e))
    case False{} Some{+ds}:
      es => er => e => big => Empty.absurd(&f:Nat -> @+cs:List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> {Wa.Wasm.run(f, C.Compiler.compile.of(False{}, Some{ds}), i, Wa.Wasm.Engine{m, [], True{}, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, need.big(p, ds, i, n, m, er, es, big))
    case True{} None{}:
      es => er => e => big => Empty.absurd(&f:Nat -> @+cs:List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> {Wa.Wasm.run(f, C.Compiler.compile.of(True{}, None{}), i, Wa.Wasm.Engine{m, [], True{}, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, gives.none(o, e))
    case True{} Some{+ds}:
      +es => +er => e => big => em2.cg(p, ds, i, m, o, er, es,
        em.of(p, i, n, o, m, True{}, Some{ds})(es, er, e, big))

# enough_memory, of the old model
def old.enough_memory(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32,
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory32(m)) == True{} : Bool}) ->
  &f:Nat -> @+cs:List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
    {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, [], True{}, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  em2.of(p, i, n, o, m, Mc.Img.small(p, 0), Bk.Book.read(p))({==}, {==}, e, big)

# in_subset, by the cases of Compiler.compile: a module that halts at once is
# in the subset, and so, by A, is the compiled machine's, since by B it never traps
def is.of(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, small: Bool,
  r: Maybe<List<&2, Bk.Def>>) ->
  {Mc.Img.small(p, 0) == small : Bool} -> {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>} ->
  {Gr.Wasm.run(f, C.Compiler.compile.of(small, r), i, Gr.Wasm.Engine{m, gs}) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  match small r:
    case False{} _:
      es => er => e => H.halt.in_subset.proof(f, 1, i, Gr.Wasm.Engine{m, gs}, {==},
        (%compile.big(r) : {Gr.Wasm.run(f, _, i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; e))
    case True{} None{}:
      es => er => e => H.halt.in_subset.proof(f, 2, i, Gr.Wasm.Engine{m, gs}, {==},
        (%compile.unread() : {Gr.Wasm.run(f, _, i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; e))
    case True{} Some{+ds}:
      +es => +er => e => cg_wasm.in_subset(f, p, ds, i, m, gs, er, es, x => cg.safe(p, ds, i, m, x, er, es))(
        (%compile.cg(ds) : {Gr.Wasm.run(f, _, i, Gr.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; e))

# in_subset, by the parts of the engine
def is.eng(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, eng: Gr.Wasm.Engine) ->
  {Gr.Wasm.run(f, C.Compiler.compile(p), i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  match eng:
    case Gr.Wasm.Engine{+m, +gs}:
      e => is.of(f, p, i, m, gs, Mc.Img.small(p, 0), Bk.Book.read(p))({==}, {==}, e)

# in_subset, on any engine
def is.any(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, eng: Wa.Wasm.Engine) ->
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  match eng:
    case Wa.Wasm.Engine{+m, +gs, +a, +cs}:
      e => is.eng(f, p, i, Gr.Wasm.Engine{m, gs})(
        rf.unsupported(Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs}),
          Gr.Wasm.run(f, C.Compiler.compile(p), i, Gr.Wasm.Engine{m, gs}),
          Rf.run.refusals(f, C.Compiler.compile(p), i, m, gs, a, cs), e))

# The laws of the model
# ---------------------
#
# The model gives, on every module that the old model runs, the old outcome on
# the old engine of the same choices (Wasm/spec.bend: simulation); the
# compiled module is one of them (in_subset of the old model). So each law
# of the old model above gives the law of the model.

# the old outcome of an outcome: Sim.outcome undone
def outcome.down(o: Wn.Wasm.Outcome) -> Wa.Wasm.Outcome:
  match o:
    case Wn.Wasm.Outcome.result{bs}:
      Wa.Wasm.Outcome.result{bs}
    case Wn.Wasm.Outcome.out_of_memory{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case Wn.Wasm.Outcome.out_of_stack{}:
      Wa.Wasm.Outcome.out_of_stack{}
    case Wn.Wasm.Outcome.refused{}:
      Wa.Wasm.Outcome.refused{}
    case Wn.Wasm.Outcome.no_result{}:
      Wa.Wasm.Outcome.no_result{}
    case Wn.Wasm.Outcome.unsupported{}:
      Wa.Wasm.Outcome.unsupported{}
    case Wn.Wasm.Outcome.trap{}:
      Wa.Wasm.Outcome.trap{}
    case Wn.Wasm.Outcome.not_done{}:
      Wa.Wasm.Outcome.not_done{}

# Sim.outcome loses nothing
def outcome.down.up(x: Wa.Wasm.Outcome) -> {x == outcome.down(WS.Sim.outcome(x)) : Wa.Wasm.Outcome}:
  match x:
    case Wa.Wasm.Outcome.result{bytes}:
      {==}
    case Wa.Wasm.Outcome.out_of_memory{}:
      {==}
    case Wa.Wasm.Outcome.out_of_stack{}:
      {==}
    case Wa.Wasm.Outcome.refused{}:
      {==}
    case Wa.Wasm.Outcome.no_result{}:
      {==}
    case Wa.Wasm.Outcome.unsupported{}:
      {==}
    case Wa.Wasm.Outcome.trap{}:
      {==}
    case Wa.Wasm.Outcome.not_done{}:
      {==}

# the run of the model, of the old run on an old engine d of its choices
def sim.up(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wn.Wasm.Engine, +d: Wa.Wasm.Engine,
  +x: Wa.Wasm.Outcome, +y: Wn.Wasm.Outcome,
  +ed: {WS.Sim.engine(e) == d : Wa.Wasm.Engine},
  ok: {Wa.Wasm.run(f, w, i, d) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
  h: {Wa.Wasm.run(f, w, i, d) == x : Wa.Wasm.Outcome},
  ey: {WS.Sim.outcome(x) == y : Wn.Wasm.Outcome}) ->
  {Wn.Wasm.run(f, w, i, e) == y : Wn.Wasm.Outcome}:
  %ey : {Wn.Wasm.run(f, w, i, e) == _ : Wn.Wasm.Outcome}
  %h : {Wn.Wasm.run(f, w, i, e) == WS.Sim.outcome(_) : Wn.Wasm.Outcome}
  %ed : {Wn.Wasm.run(f, w, i, e) == WS.Sim.outcome(Wa.Wasm.run(f, w, i, _)) : Wn.Wasm.Outcome}
  WS.simulation(f, w, i, e,
    (%Equal.sym(Wa.Wasm.Engine, WS.Sim.engine(e), d, ed) : {Wa.Wasm.run(f, w, i, _) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; ok))

# the old run, of the run of the model
def sim.down(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wn.Wasm.Engine,
  +y: Wn.Wasm.Outcome, +x: Wa.Wasm.Outcome,
  ok: {Wa.Wasm.run(f, w, i, WS.Sim.engine(e)) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
  h: {Wn.Wasm.run(f, w, i, e) == y : Wn.Wasm.Outcome},
  ex: {outcome.down(y) == x : Wa.Wasm.Outcome}) ->
  {Wa.Wasm.run(f, w, i, WS.Sim.engine(e)) == x : Wa.Wasm.Outcome}:
  %ex : {Wa.Wasm.run(f, w, i, WS.Sim.engine(e)) == _ : Wa.Wasm.Outcome}
  %h : {Wa.Wasm.run(f, w, i, WS.Sim.engine(e)) == outcome.down(_) : Wa.Wasm.Outcome}
  %Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run(f, w, i, e), WS.Sim.outcome(Wa.Wasm.run(f, w, i, WS.Sim.engine(e))), WS.simulation(f, w, i, e, ok)) :
    {Wa.Wasm.run(f, w, i, WS.Sim.engine(e)) == outcome.down(_) : Wa.Wasm.Outcome}
  outcome.down.up(Wa.Wasm.run(f, w, i, WS.Sim.engine(e)))

def S.no_wrong_result(f, p, i, eng, o, e):
  nwr.any(f, p, i, WS.Sim.engine(eng), o)(
    sim.down(f, C.Compiler.compile(p), i, eng, Wn.Wasm.Outcome.result{o}, Wa.Wasm.Outcome.result{o},
      is.any(f, p, i, WS.Sim.engine(eng)), e, {==}))

# the outcomes of no_other_failure, from the old run on d to the run of the
# model on e
def nof.up(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wn.Wasm.Engine, +d: Wa.Wasm.Engine,
  +o: List<&2, Word(8n)>,
  +ed: {WS.Sim.engine(e) == d : Wa.Wasm.Engine},
  ok: {Wa.Wasm.run(f, w, i, d) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
  c: Or({Wa.Wasm.run(f, w, i, d) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    Or({Wa.Wasm.run(f, w, i, d) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome},
    Or({Wa.Wasm.run(f, w, i, d) == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome},
      {Wa.Wasm.run(f, w, i, d) == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome})))) ->
  Or({Wn.Wasm.run(f, w, i, e) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
    Or({Wn.Wasm.run(f, w, i, e) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
    Or({Wn.Wasm.run(f, w, i, e) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
      {Wn.Wasm.run(f, w, i, e) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome}))):
  match c:
    case Inl{h}:
      Inl{sim.up(f, w, i, e, d, Wa.Wasm.Outcome.result{o}, Wn.Wasm.Outcome.result{o}, ed, ok, h, {==})}
    case Inr{Inl{h}}:
      Inr{Inl{sim.up(f, w, i, e, d, Wa.Wasm.Outcome.out_of_memory{}, Wn.Wasm.Outcome.out_of_memory{}, ed, ok, h, {==})}}
    case Inr{Inr{Inl{h}}}:
      Inr{Inr{Inl{sim.up(f, w, i, e, d, Wa.Wasm.Outcome.out_of_stack{}, Wn.Wasm.Outcome.out_of_stack{}, ed, ok, h, {==})}}}
    case Inr{Inr{Inr{h}}}:
      Inr{Inr{Inr{sim.up(f, w, i, e, d, Wa.Wasm.Outcome.refused{}, Wn.Wasm.Outcome.refused{}, ed, ok, h, {==})}}}

# no_other_failure, of the old one's on the old engine of m pages, in its fuel
def nof.new(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +m: Word(64n),
  s: &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> ->
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{WS.Sim.pages(m), gs, a, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{WS.Sim.pages(m), gs, a, cs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome},
    Or({Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{WS.Sim.pages(m), gs, a, cs}) == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome},
      {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{WS.Sim.pages(m), gs, a, cs}) == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome})))) ->
  &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> -> @+x:List<&2, Bool> ->
    Or({Wn.Wasm.run(f, C.Compiler.compile(p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
    Or({Wn.Wasm.run(f, C.Compiler.compile(p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
    Or({Wn.Wasm.run(f, C.Compiler.compile(p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
      {Wn.Wasm.run(f, C.Compiler.compile(p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome}))):
  (+f, q) = s
  (f, gs => a => cs => x => nof.up(f, C.Compiler.compile(p), i, Wn.Wasm.Engine{m, gs, a, cs, x},
    Wa.Wasm.Engine{WS.Sim.pages(m), gs, a, cs}, o, {==},
    is.any(f, p, i, Wa.Wasm.Engine{WS.Sim.pages(m), gs, a, cs}), q(gs)(a)(cs)))

def S.no_other_failure(p, i, n, o, m, e):
  nof.new(p, i, o, m, old.no_other_failure(p, i, n, o, WS.Sim.pages(m), e))

# the model holds n frames at each call exactly when the old model does
def holds.eq(cs: List<&2, Nat>, +n: Nat) -> {Wn.Wasm.holds(cs, n) == Wa.Wasm.holds(cs, n) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, rest}:
      Equal.cong(Bool, Bool, z => Nat.is_le(n, c) && z, Wn.Wasm.holds(rest, n), Wa.Wasm.holds(rest, n), holds.eq(rest, n))

# min(a, b) is a when a <= b, and b when not
def min.under(+a: Nat, +b: Nat, e: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          Empty.absurd({Nat.min(1n+ap, 0n) == 1n+ap : Nat}, PN.false_ne_true(e))
        case 1n+bp:
          Equal.cong(Nat, Nat, z => 1n+z, Nat.min(ap, bp), ap, min.under(ap, bp, e))

def min.over(+a: Nat, +b: Nat, e: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a:
    case 0n:
      match b:
        case 0n:
          Empty.absurd({Nat.min(0n, 0n) == 0n : Nat}, PN.true_ne_false(e))
        case 1n+bp:
          Empty.absurd({Nat.min(0n, 1n+bp) == 1n+bp : Nat}, PN.true_ne_false(e))
    case 1n+ap:
      match b:
        case 0n:
          {==}
        case 1n+bp:
          Equal.cong(Nat, Nat, z => 1n+z, Nat.min(ap, bp), bp, min.over(ap, bp, e))

# the old min of a U32 and itself is it
def min.same.if(b: Bool, +a: U32) -> {Wa.Wasm.min.if(b, a, a) == a : U32}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def min.same(+a: U32) -> {Wa.Wasm.min(a, a) == a : U32}:
  min.same.if(U32.is_le(a, a), a)

# the old min of the U32 of n <= 65536 and 65536 is n, by the comparison c of
# the two
def min.from_nat(c: Cmp, +n: Nat, ec: {U32.cmp(U32.from_nat(n), 65536) == c : Cmp},
  +h: PN.Le(n, U32.to_nat(65536))) ->
  {U32.to_nat(Wa.Wasm.min.if(Cmp.is_le(c), U32.from_nat(n), 65536)) == n : Nat}:
  match c:
    case LT{}:
      MO.tofrom(n, 65536, h)
    case EQ{}:
      MO.tofrom(n, 65536, h)
    case GT{}:
      Empty.absurd({U32.to_nat(Wa.Wasm.min.if(False{}, U32.from_nat(n), 65536)) == n : Nat},
        PN.not_succ_le(U32.to_nat(65536), PN.le_trans(1n+U32.to_nat(65536), n, U32.to_nat(65536),
          PN.le_rw_r(1n+U32.to_nat(65536), U32.to_nat(U32.from_nat(n)), n, MO.tofrom(n, 65536, h),
            (%ec : PN.Rel(_, U32.to_nat(U32.from_nat(n)), U32.to_nat(65536)); PN.U32.rel(U32.from_nat(n), 65536))), h)))

# the pages of Program.memory, by whether they are at most 65536
def memory.min.if(b: Bool, +n: Nat, +e: {Nat.is_le(n, 65536n) == b : Bool}) ->
  {Nat.min(n, 65536n) == U32.to_nat(Wa.Wasm.min(WS.Sim.pages.if(b, n), 65536)) : Nat}:
  match b:
    case True{}:
      Equal.trans(Nat, Nat.min(n, 65536n), n, U32.to_nat(Wa.Wasm.min(WS.Sim.pages.if(True{}, n), 65536)),
        min.under(n, 65536n, e),
        Equal.sym(Nat, U32.to_nat(Wa.Wasm.min(WS.Sim.pages.if(True{}, n), 65536)), n,
          min.from_nat(U32.cmp(U32.from_nat(n), 65536), n, {==},
            PN.le_trans(n, 65536n, U32.to_nat(65536), PN.toLe(n, 65536n, e), PN.le_65536()))))
    case False{}:
      Equal.trans(Nat, Nat.min(n, 65536n), 65536n, U32.to_nat(Wa.Wasm.min(WS.Sim.pages.if(False{}, n), 65536)),
        min.over(n, 65536n, e),
        (%Equal.sym(U32, Wa.Wasm.min(WS.Sim.pages.if(False{}, n), 65536), 65536, min.same(65536)) : {65536n == U32.to_nat(_) : Nat};
          SRS.le.antisym(65536n, U32.to_nat(65536), PN.le_65536(), Unit{})))

# 65536 × a = 65536 × b, when a = b
def memory.mul(-a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.mul(65536n, a) == Nat.mul(65536n, b) : Nat}:
  %e : {Nat.mul(65536n, a) == Nat.mul(65536n, _) : Nat}
  {==}

# the memory of m pages is the old memory of their old pages
def memory.eq(+m: Word(64n)) -> {Pg.Program.memory(m) == Pg.Program.memory32(WS.Sim.pages(m)) : Nat}:
  memory.mul(Nat.min(Word.to_nat(64n, m), 65536n), U32.to_nat(Wa.Wasm.min(WS.Sim.pages(m), 65536)),
    memory.min.if(Nat.is_le(Word.to_nat(64n, m), 65536n), Word.to_nat(64n, m), {==}))

# enough_memory, of the old one's on the old engine of m pages, in its fuel
def em.new(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +m: Word(64n),
  s: &f:Nat -> @+cs:List<&2, Nat> -> {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
    {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{WS.Sim.pages(m), [], True{}, cs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
    {Wn.Wasm.run(f, C.Compiler.compile(p), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}:
  (+f, q) = s
  (f, cs => deep => x => sim.up(f, C.Compiler.compile(p), i, Wn.Wasm.Engine{m, [], True{}, cs, x},
    Wa.Wasm.Engine{WS.Sim.pages(m), [], True{}, cs}, Wa.Wasm.Outcome.result{o}, Wn.Wasm.Outcome.result{o}, {==},
    is.any(f, p, i, Wa.Wasm.Engine{WS.Sim.pages(m), [], True{}, cs}),
    q(cs)((%holds.eq(cs, Pg.Program.frames()) : {_ == True{} : Bool}; deep)), {==}))

def S.enough_memory(p, i, n, o, m, e, big):
  em.new(p, i, o, m, old.enough_memory(p, i, n, o, WS.Sim.pages(m), e,
    (%memory.eq(m) : {Nat.is_le(Pg.Program.need(p, i, n), _) == True{} : Bool}; big)))

def S.in_subset(f, p, i, eng):
  h => is.any(f, p, i, WS.Sim.engine(eng))(
    sim.down(f, C.Compiler.compile(p), i, eng, Wn.Wasm.Outcome.unsupported{}, Wa.Wasm.Outcome.unsupported{},
      is.any(f, p, i, WS.Sim.engine(eng)), h, {==}))
