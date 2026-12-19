# compiler: the proofs of the laws of AGENTS.md 3.6.1
# ====================================================
#
# The laws of spec.bend follow from two layers for the compiled module
# Cg.compile(ds) = Cg.Result{funcs, cells}:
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
#     AGENTS.md 3.9.1.4, it gives it.

import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Wasm/impl.bend as Wa
import ../Program/impl.bend as Pg
import ./Cir/impl.bend as Cr
import ./Machine/impl.bend as Mc
import ./Codegen/impl.bend as Cg
import ./impl.bend as C
import ./Fast/Nil/emit.bend as Emit
import ./Fast/Nil/eval.bend as EvalNil
import ./Fast/Nil/wasm.bend as RunNil
import ./Fast/Nil/room.bend as Room
import ./Fast/Nil/transfer.bend as Transfer
import ./Fast/proof.bend as FP
import ./spec.bend as S
import ./need_big.bend as PN
import ./img_small.bend as PI
import ./Cir/halt.bend as H
import ./Cir/runs_as_cir.bend as R
import ./Codegen/runs_as_eval.bend as CgR
import ./Machine/moves/round.bend as Round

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
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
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
  e: {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  R.cg_wasm.sound(f, p, ds, i, m, gs, o, rd, small, safe, e)

def cg_wasm.result(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> ->
  Or({Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  R.cg_wasm.result(n, p, ds, i, m, o, rd, small, e)

def cg_wasm.oom(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> ->
  {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  R.cg_wasm.oom(n, p, ds, i, m, rd, small, e)

def cg_wasm.result.all(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  R.cg_wasm.result.all(n, p, ds, i, m, o, rd, small, e)

def cg_wasm.in_subset(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +gs: List<&2, Bool>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
) -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  R.cg_wasm.in_subset(f, p, ds, i, m, gs, rd, small, safe)

# Layer B obligations (wired to Codegen/runs_as_eval.bend)
# --------------------------------------------------------

def cg.result.eq(+n: Nat, r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32) ->
  {CgR.CgResult(n, r, i, m) == R.cg.result(n, r, i, m) : Wa.Wasm.Outcome}:
  match r:
    case Cg.Cg.Result{_, _}:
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
  big: {Nat.is_le(Pg.Program.need(p, i, k), Pg.Program.memory(m)) == True{} : Bool}
) -> &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  CgR.cg.eq.bang(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds},
    &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, rd)(+rd2 =>
    CgR.cg.eq.bang(Bool, Mc.Img.small(p, 0), True{},
      &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, small)(+sm2 =>
      CgR.cg.eq.bang(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))), Some{o},
        &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, e)(+e2 =>
        CgR.cg.eq.bang(Bool, Nat.is_le(Pg.Program.need(p, i, k), Pg.Program.memory(m)), True{},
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
def compile.big(+p: List<&2, Word(8n)>, -r: Maybe<List<&2, Bk.Def>>) ->
  {C.Compiler.fueled(C.Compiler.budget(p), False{}, r) == C.Compiler.halt(1) : List<&2, Word(8n)>}:
  {==}

# the compiler's module of a book of fewer than 2^26 bytes that Book.read
# cannot read is the module that halts with 2
def compile.unread(+p: List<&2, Word(8n)>) ->
  {C.Compiler.fueled(C.Compiler.budget(p), True{}, None{}) == C.Compiler.halt(2) : List<&2, Word(8n)>}:
  {==}

# The reference backend emits exactly the module covered by the machine proofs.
def compile.cg(+ds: List<&2, Bk.Def>) ->
  {C.Compiler.reference(ds) == C.Compiler.module.cg(Cg.Cg.compile(ds)) : List<&2, Word(8n)>}:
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
  {Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), small, r), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} ->
  &k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match small r:
    case False{} _:
      es => er => e => Empty.absurd(&k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
        H.halt.no_result.proof(f, 1, i, Wa.Wasm.Engine{m, gs}, o, {==},
          (%compile.big(p, r) : {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e)))
    case True{} None{}:
      es => er => e => Empty.absurd(&k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
        H.halt.no_result.proof(f, 2, i, Wa.Wasm.Engine{m, gs}, o, {==},
          (%compile.unread(p) : {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e)))
    case True{} Some{+ds}:
      +es => +er => FP.Fast.choose(C.Compiler.budget(p),
        +w => {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} ->
          &k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
        ds,
        e => nwr.machine(p, ds, i, m, o, er, es,
          cg_wasm.sound(f, p, ds, i, m, gs, o, er, es, x => cg.safe(p, ds, i, m, x, er, es),
            (%compile.cg(ds) : {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e))),
        ok => e => (1n, gives.read.at(p, ds, i, o, 1n, er,
          (%Equal.sym(List<&2, Word(8n)>, o, [], Transfer.sound(f, i, m, gs, o, RunNil.all(i, m, gs), e)) :
            {Pg.Program.gives.of(Some{ds}, i, 1n) == Some{_} : Maybe<&2, List<&2, Word(8n)>>};
            EvalNil.gives(C.Compiler.budget(p), ds, i, ok)))))

# no_wrong_result, by the parts of the engine
def nwr.eng(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, eng: Wa.Wasm.Engine, +o: List<&2, Word(8n)>) ->
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} -> &k:Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match eng:
    case Wa.Wasm.Engine{+m, +gs}:
      e => nwr.of(f, p, i, m, gs, o, Mc.Img.small(p, 0), Bk.Book.read(p))({==}, {==}, e)

def S.no_wrong_result(f, p, i, eng, o, e):
  nwr.eng(f, p, i, eng, o)(e)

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

# Preserve the reference wrapper without unfolding the encoder.
def run.cg(+f: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +x: Wa.Wasm.Outcome,
  ef: {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, eng) == x : Wa.Wasm.Outcome}) ->
  {Wa.Wasm.run(f, C.Compiler.reference(ds), i, eng) == x : Wa.Wasm.Outcome}:
  %Equal.sym(List<&2, Word(8n)>, C.Compiler.reference(ds), C.Compiler.module.cg(Cg.Cg.compile(ds)),
    compile.cg(ds)) : {Wa.Wasm.run(f, _, i, eng) == x : Wa.Wasm.Outcome}
  ef

# no_other_failure, for a book that the compiler reads: the module's outcome
# is the compiled machine's
def nof.or(+f: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +o: List<&2, Word(8n)>,
  c: Or({Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, eng) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  Or({Wa.Wasm.run(f, C.Compiler.reference(ds), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.reference(ds), i, eng) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match c:
    case Inl{a}:
      Inl{run.cg(f, ds, i, eng, Wa.Wasm.Outcome.result{o}, a)}
    case Inr{b}:
      Inr{run.cg(f, ds, i, eng, Wa.Wasm.Outcome.out_of_memory{}, b)}

def nof.result(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.reference(ds), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.reference(ds), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, q) = s
  (f, gs => nof.or(f, ds, i, Wa.Wasm.Engine{m, gs}, o, q(gs)))

def nof.oom(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, -o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.reference(ds), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.reference(ds), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, ef) = s
  (f, gs => Inr{run.cg(f, ds, i, Wa.Wasm.Engine{m, gs}, Wa.Wasm.Outcome.out_of_memory{}, ef(gs))})

# by B, the compiled machine gives the result or runs out of memory, and so,
# by A, does its module, in one fuel for all of the engine's answers
def nof.machine(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +es: {Mc.Img.small(p, 0) == True{} : Bool},
  s: &n:Nat -> Or({R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.reference(ds), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.reference(ds), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+n, c) = s
  match c:
    case Inl{a}:
      nof.result(ds, i, m, o, cg_wasm.result(n, p, ds, i, m, o, er, es, a))
    case Inr{b}:
      nof.oom(ds, i, m, o, cg_wasm.oom(n, p, ds, i, m, er, es, b))

# a module that halts with 1 runs out of memory
def nof.halt(+i: List<&2, Word(8n)>, +m: U32, -o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, ef) = s
  (f, gs => Inr{ef(gs)})

def nof.of(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32, small: Bool,
  r: Maybe<List<&2, Bk.Def>>) ->
  {Mc.Img.small(p, 0) == small : Bool} -> {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>} ->
  {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), small, r), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), small, r), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match small r:
    case False{} _:
      es => er => e => (%Equal.sym(List<&2, Word(8n)>, C.Compiler.fueled(C.Compiler.budget(p), False{}, r), C.Compiler.halt(1), compile.big(p, r)) :
        &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome});
        nof.halt(i, m, o, H.halt.oom.proof(i, m)))
    case True{} None{}:
      es => er => e => Empty.absurd(
        &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), True{}, None{}), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), True{}, None{}), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}),
        gives.none(o, e))
    case True{} Some{+ds}:
      +es => +er => +e => FP.Fast.choose(C.Compiler.budget(p),
        +w => &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
            {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}),
        ds,
        nof.machine(p, ds, i, m, o, er, es, cg.complete(p, ds, i, m, n, o, er, es, e)),
        ok => (49n, +gs =>
          (%Equal.sym(List<&2, Word(8n)>, o, [], EvalNil.unique(C.Compiler.budget(p), ds, i, n, o, ok, e)) :
            Or({Wa.Wasm.run(49n, Emit.bytes(), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{_} : Wa.Wasm.Outcome},
               {Wa.Wasm.run(49n, Emit.bytes(), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome});
            RunNil.all(i, m, gs))))

def S.no_other_failure(p, i, n, o, m, e):
  nof.of(p, i, n, o, m, Mc.Img.small(p, 0), Bk.Book.read(p))({==}, {==}, e)

# enough_memory: a book of 2^26 bytes or more that Book.read reads asks more
# memory than a module can have; for one that the compiler reads, B then A
def em.result(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> {Wa.Wasm.run(f, C.Compiler.reference(ds), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f, ef) = s
  (f, run.cg(f, ds, i, Wa.Wasm.Engine{m, []}, Wa.Wasm.Outcome.result{o}, ef))

def em.machine(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +es: {Mc.Img.small(p, 0) == True{} : Bool},
  s: &n:Nat -> {R.cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> {Wa.Wasm.run(f, C.Compiler.reference(ds), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+n, en) = s
  em.result(ds, i, m, o, cg_wasm.result.all(n, p, ds, i, m, o, er, es, en))

def em.of(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: U32, small: Bool,
  r: Maybe<List<&2, Bk.Def>>) ->
  {Mc.Img.small(p, 0) == small : Bool} -> {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>} ->
  {Pg.Program.gives.of(r, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
  {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool} ->
  &f:Nat -> {Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), small, r), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match small r:
    case False{} None{}:
      es => er => e => big => Empty.absurd(
        &f:Nat -> {Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), False{}, None{}), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        gives.none(o, e))
    case False{} Some{+ds}:
      es => er => e => big => Empty.absurd(
        &f:Nat -> {Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), False{}, Some{ds}), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        need.big(p, ds, i, n, m, er, es, big))
    case True{} None{}:
      es => er => e => big => Empty.absurd(
        &f:Nat -> {Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), True{}, None{}), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        gives.none(o, e))
    case True{} Some{+ds}:
      +es => +er => +e => +big => FP.Fast.choose(C.Compiler.budget(p),
        +w => &f:Nat -> {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        ds,
        em.machine(p, ds, i, m, o, er, es,
          cg.memory(p, ds, i, m, n, o, er, es, e, big)),
        ok => (49n,
          (%Equal.sym(List<&2, Word(8n)>, o, [], EvalNil.unique(C.Compiler.budget(p), ds, i, n, o, ok, e)) :
            {Wa.Wasm.run(49n, Emit.bytes(), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{_} : Wa.Wasm.Outcome};
            RunNil.enough(i, m, Room.room(p, ds, i, n, m, er, big)))))

def S.enough_memory(p, i, n, o, m, e, big):
  em.of(p, i, n, o, m, Mc.Img.small(p, 0), Bk.Book.read(p))({==}, {==}, e, big)

# in_subset, by the cases of Compiler.compile: a module that halts at once is
# in the subset, and so, by A, is the compiled machine's, since by B it never traps
def is.of(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, small: Bool,
  r: Maybe<List<&2, Bk.Def>>) ->
  {Mc.Img.small(p, 0) == small : Bool} -> {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>} ->
  {Wa.Wasm.run(f, C.Compiler.fueled(C.Compiler.budget(p), small, r), i, Wa.Wasm.Engine{m, gs}) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  match small r:
    case False{} _:
      es => er => e => H.halt.in_subset.proof(f, 1, i, Wa.Wasm.Engine{m, gs}, {==},
        (%compile.big(p, r) : {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; e))
    case True{} None{}:
      es => er => e => H.halt.in_subset.proof(f, 2, i, Wa.Wasm.Engine{m, gs}, {==},
        (%compile.unread(p) : {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; e))
    case True{} Some{+ds}:
      +es => +er => FP.Fast.choose(C.Compiler.budget(p),
        +w => {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
        ds,
        e => cg_wasm.in_subset(f, p, ds, i, m, gs, er, es, x => cg.safe(p, ds, i, m, x, er, es))(
          (%compile.cg(ds) : {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; e)),
        ok => Transfer.safe(f, i, m, gs, RunNil.all(i, m, gs)))

# in_subset, by the parts of the engine
def is.eng(+f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, eng: Wa.Wasm.Engine) ->
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  match eng:
    case Wa.Wasm.Engine{+m, +gs}:
      e => is.of(f, p, i, m, gs, Mc.Img.small(p, 0), Bk.Book.read(p))({==}, {==}, e)

def S.in_subset(f, p, i, eng):
  is.eng(f, p, i, eng)
