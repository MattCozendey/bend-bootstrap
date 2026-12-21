import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Wasm/impl.bend as Wn
import ../../Compiler/impl.bend as Fallback
import ../../Compiler/spec.bend as CS
import ../../Compiler/proof.bend as CP
import ../../Compiler/Codegen/sem_bapps.bend as LawFillBapps
import ../../Compiler/Codegen/sem_dtail.bend as LawFillDtail
import ../../Supercompiler/impl.bend as Opt
import ../Runtime/proof.bend as RP
import ./impl.bend as Rt
import ./eval_id_proof.bend as RI
import ./wasm_id_proof.bend as RWP

# Backend.Router.proof
# ====================
#
# Proves ALL FOUR README 2.5 compiler laws (`no_wrong_result`, `no_other_failure`,
# `enough_memory`, `in_subset`) for the supercompiled native-routed compiler
# `Router.compile_opt(opt_fuel, p)` (for EVERY `opt_fuel: U32`, EVERY book `p`,
# EVERY input `i`, and EVERY Wasm 3.0 engine `eng`) and `Router.compile(p)`.
#
# Combines:
#   - `Router/wasm_id_proof.bend` (`Wasm.run` execution of the 64-bit native fast path)
#   - `Router/eval_id_proof.bend` (`Eval` + `Opt.book_safe` soundness & completeness)
#   - `Compiler/spec.bend` + `Compiler/proof.bend` (proven fallback path)

# Bridge lemma: fast route emits the exact same bytes as RP.id_module_bytes().
# Rewriting via this lemma keeps Wn.Wasm.run syntactic in all 4 *.fast proofs
# so Lean 4 never unfolds decode/valid on both sides.
def RouterP.fast_eq_id(p: List<&2, Word(8n)>) ->
  {Rt.Router.compile.routed(Rt.Router.decide.of(True{}), p) == RP.RP.id_module_bytes() : List<&2, Word(8n)>}:
  {==}

# 1. Law 1: no_wrong_result
# -------------------------

def RouterP.nwr.unpack(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  hoi: {o == i : List<&2, Word(8n)>},
  sub: Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{i} : Maybe<&2, List<&2, Word(8n)>>}>
) -> &n:Nat -> {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match sub:
    case Tuple{+n, hn}:
      (n,
        (%Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, er) :
          {Pg.Program.gives.of(_, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
         %Equal.sym(List<&2, Word(8n)>, o, i, hoi) :
          {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{_} : Maybe<&2, List<&2, Word(8n)>>};
         hn))

def RouterP.nwr.fast(
  fast: Bool, +opt_fuel: U32, +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine, +o: List<&2, Word(8n)>,
  er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  ef: {Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())) == fast : Bool},
  e: {Wn.Wasm.run(f, Rt.Router.compile.routed(Rt.Router.decide.of(fast), p), i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}
) -> &n:Nat -> {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match fast:
    case False{}:
      CS.no_wrong_result(f, p, i, eng, o, e)
    case True{}:
      +e_id : {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome} =
        (%RouterP.fast_eq_id(p) : {Wn.Wasm.run(f, _, i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}; e)
      +hoi = RWP.RWP.id_sound(f, i, eng, o, e_id)
      RouterP.nwr.unpack(p, ds, i, o, er, hoi, RI.RI.fast_opt_main_gives(opt_fuel, ds, i, ef))

def RouterP.nwr.of(
  r: Maybe<List<&2, Bk.Def>>, +opt_fuel: U32, +f: Nat, +p: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine, +o: List<&2, Word(8n)>,
  er: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>},
  e: {Wn.Wasm.run(f, Rt.Router.compile.of(opt_fuel, r, p), i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}
) -> &n:Nat -> {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case None{}:
      CS.no_wrong_result(f, p, i, eng, o, e)
    case Some{+ds}:
      RouterP.nwr.fast(
        Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())),
        opt_fuel, f, p, ds, i, eng, o, er, {==}, e)

def RouterP.no_wrong_result(
  +opt_fuel: U32, +f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>,
  +eng: Wn.Wasm.Engine, +o: List<&2, Word(8n)>,
  e: {Wn.Wasm.run(f, Rt.Router.compile_opt(opt_fuel, p), i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}
) -> &n:Nat -> {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  RouterP.nwr.of(Bk.Book.read(p), opt_fuel, f, p, i, eng, o, {==}, e)

# 2. Law 2: no_other_failure
# --------------------------

def RouterP.nof.fast(
  fast: Bool, +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  ef: {Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())) == fast : Bool},
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> -> @+x:List<&2, Bool> ->
  Or({Wn.Wasm.run(f, Rt.Router.compile.routed(Rt.Router.decide.of(fast), p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
    Or({Wn.Wasm.run(f, Rt.Router.compile.routed(Rt.Router.decide.of(fast), p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
      Or({Wn.Wasm.run(f, Rt.Router.compile.routed(Rt.Router.decide.of(fast), p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run(f, Rt.Router.compile.routed(Rt.Router.decide.of(fast), p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome}))):
  match fast:
    case False{}:
      CS.no_other_failure(p, i, n, o, m, e)
    case True{}:
      +hds : {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} =
        (%er : {Pg.Program.gives.of(_, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e)
      +hoi = RI.RI.fast_opt_main_unique(opt_fuel, ds, i, n, o, ef, hds)
      %Equal.sym(List<&2, Word(8n)>, Rt.Router.compile.routed(Rt.Router.decide.of(True{}), p), RP.RP.id_module_bytes(), RouterP.fast_eq_id(p)) :
        &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> -> @+x:List<&2, Bool> ->
          Or({Wn.Wasm.run(f, _, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
            Or({Wn.Wasm.run(f, _, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
              Or({Wn.Wasm.run(f, _, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
                {Wn.Wasm.run(f, _, i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome})))
      %Equal.sym(List<&2, Word(8n)>, o, i, hoi) :
        &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> -> @+x:List<&2, Bool> ->
          Or({Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{_} : Wn.Wasm.Outcome},
            Or({Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
              Or({Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
                {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome})))
      RWP.RWP.id_no_other_failure(i, m)

def RouterP.nof.of(
  r: Maybe<List<&2, Bk.Def>>, +opt_fuel: U32, +p: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  er: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>},
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> -> @+x:List<&2, Bool> ->
  Or({Wn.Wasm.run(f, Rt.Router.compile.of(opt_fuel, r, p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
    Or({Wn.Wasm.run(f, Rt.Router.compile.of(opt_fuel, r, p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
      Or({Wn.Wasm.run(f, Rt.Router.compile.of(opt_fuel, r, p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run(f, Rt.Router.compile.of(opt_fuel, r, p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome}))):
  match r:
    case None{}:
      CS.no_other_failure(p, i, n, o, m, e)
    case Some{+ds}:
      RouterP.nof.fast(
        Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())),
        opt_fuel, p, ds, i, n, o, m, er, {==}, e)

def RouterP.no_other_failure(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat,
  +o: List<&2, Word(8n)>, +m: Word(64n),
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> -> @+x:List<&2, Bool> ->
  Or({Wn.Wasm.run(f, Rt.Router.compile_opt(opt_fuel, p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
    Or({Wn.Wasm.run(f, Rt.Router.compile_opt(opt_fuel, p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
      Or({Wn.Wasm.run(f, Rt.Router.compile_opt(opt_fuel, p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run(f, Rt.Router.compile_opt(opt_fuel, p), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome}))):
  RouterP.nof.of(Bk.Book.read(p), opt_fuel, p, i, n, o, m, {==}, e)

# 3. Law 3: enough_memory
# -----------------------

def RouterP.em.fast(
  fast: Bool, +opt_fuel: U32, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  +er: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  ef: {Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())) == fast : Bool},
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
  {Wn.Wasm.run(f, Rt.Router.compile.routed(Rt.Router.decide.of(fast), p), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}:
  match fast:
    case False{}:
      CS.enough_memory(p, i, n, o, m, e, big)
    case True{}:
      +hds : {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} =
        (%er : {Pg.Program.gives.of(_, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e)
      +hoi = RI.RI.fast_opt_main_unique(opt_fuel, ds, i, n, o, ef, hds)
      %Equal.sym(List<&2, Word(8n)>, Rt.Router.compile.routed(Rt.Router.decide.of(True{}), p), RP.RP.id_module_bytes(), RouterP.fast_eq_id(p)) :
        &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
          {Wn.Wasm.run(f, _, i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}
      %Equal.sym(List<&2, Word(8n)>, o, i, hoi) :
        &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
          {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{_} : Wn.Wasm.Outcome}
      RWP.RWP.id_enough_memory(p, i, n, m, ds, er, big)

def RouterP.em.of(
  r: Maybe<List<&2, Bk.Def>>, +opt_fuel: U32, +p: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  +er: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>},
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
  {Wn.Wasm.run(f, Rt.Router.compile.of(opt_fuel, r, p), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}:
  match r:
    case None{}:
      CS.enough_memory(p, i, n, o, m, e, big)
    case Some{+ds}:
      RouterP.em.fast(
        Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())),
        opt_fuel, p, ds, i, n, o, m, er, {==}, e, big)

def RouterP.enough_memory(
  +opt_fuel: U32, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat,
  +o: List<&2, Word(8n)>, +m: Word(64n),
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
  {Wn.Wasm.run(f, Rt.Router.compile_opt(opt_fuel, p), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}:
  RouterP.em.of(Bk.Book.read(p), opt_fuel, p, i, n, o, m, {==}, e, big)

# 4. Law 4: in_subset
# -------------------

def RouterP.is.fast(
  fast: Bool, +f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine
) -> {Wn.Wasm.run(f, Rt.Router.compile.routed(Rt.Router.decide.of(fast), p), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match fast:
    case False{}:
      CS.in_subset(f, p, i, eng)
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, Rt.Router.compile.routed(Rt.Router.decide.of(True{}), p), RP.RP.id_module_bytes(), RouterP.fast_eq_id(p)) :
        {Wn.Wasm.run(f, _, i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      RWP.RWP.id_in_subset(f, i, eng)

def RouterP.is.of(
  r: Maybe<List<&2, Bk.Def>>, +opt_fuel: U32, +f: Nat, +p: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine
) -> {Wn.Wasm.run(f, Rt.Router.compile.of(opt_fuel, r, p), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match r:
    case None{}:
      CS.in_subset(f, p, i, eng)
    case Some{ds}:
      RouterP.is.fast(
        Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())),
        f, p, i, eng)

def RouterP.in_subset(
  +opt_fuel: U32, +f: Nat, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine
) -> {Wn.Wasm.run(f, Rt.Router.compile_opt(opt_fuel, p), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  RouterP.is.of(Bk.Book.read(p), opt_fuel, f, p, i, eng)
