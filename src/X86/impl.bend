import Base
import ./shared/word.bend as W
import ./shared/memory.bend as M
import ./shared/elf.bend as El
import ./shared/exec.bend as Ex

# X86
# ===
#
# Static Linux x86-64 ELF64 execution model aligned with Anthropic Rattle's
# x86-model (X86 + X86User). X86.run(f, w, i, e) runs an ELF64 binary w in
# batch mode (argc = 1, raw stdin/stdout) in at most f instructions on engine e.
# X86.run_session(f, w, i, rs, e) runs w in framed session mode (argc = 2).
# Any binary or instruction outside the modelled portable baseline x86-64
# subset returns unsupported.

# Types
# -----

type X86.Outcome is Data:
  X86.Outcome.result{bytes: List<&2, Word(8n)>}
  X86.Outcome.out_of_memory{}
  X86.Outcome.out_of_stack{}
  X86.Outcome.refused{}
  X86.Outcome.no_result{}
  X86.Outcome.unsupported{}
  X86.Outcome.trap{}
  X86.Outcome.not_done{}

type X86.SessionOutcome is Data:
  X86.SessionOutcome.halt{reqs: List<&2, List<&2, Word(8n)>>, out: List<&2, Word(8n)>}
  X86.SessionOutcome.yield{reqs: List<&2, List<&2, Word(8n)>>}
  X86.SessionOutcome.out_of_memory{}
  X86.SessionOutcome.out_of_stack{}
  X86.SessionOutcome.refused{}
  X86.SessionOutcome.no_result{}
  X86.SessionOutcome.unsupported{}
  X86.SessionOutcome.trap{}
  X86.SessionOutcome.not_done{}

# Nondeterministic host/kernel parameters (matching Rattle X86User Launch/Kernel):
#   pages   : max 64 KiB pages granted to mmap/mremap
#   grows   : kernel answers to mremap grow requests (False = -ENOMEM)
#   accepts : whether the OS loader accepts the ELF64 image
#   calls   : stack-depth limit answers on each call instruction
#   bits    : nondeterministic CPU bits (undefined flags on shifts/mul/div)
type X86.Engine is Data:
  X86.Engine{pages: Word(64n), grows: List<&2, Bool>, accepts: Bool, calls: List<&2, Nat>, bits: List<&2, Bool>}

def X86.holds(cs: List<&2, Nat>, +n: Nat) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      Nat.is_le(n, c) && X86.holds(rest, n)

# Batch runner (argc = 1)
# -----------------------

def X86.batch.exit(is0: Bool, is1: Bool, is2: Bool, out: List<&2, Word(8n)>) -> X86.Outcome:
  match is0 is1 is2:
    case True{} _ _:
      X86.Outcome.result{out}
    case False{} True{} _:
      X86.Outcome.out_of_memory{}
    case False{} False{} True{}:
      X86.Outcome.no_result{}
    case False{} False{} False{}:
      X86.Outcome.trap{}

def X86.batch.step(st: Ex.Step, more: Ex.State -> X86.Outcome) -> X86.Outcome:
  match st:
    case Ex.Step.next{s2}:
      more(s2)
    case Ex.Step.exit{+code, out, _}:
      X86.batch.exit(W.U64.eq(code, W.U64.zero()), W.U64.eq(code, W.U64.one()), W.U64.eq(code, W.U64.from_nat(2n)), out)
    case Ex.Step.yield{_}:
      X86.Outcome.trap{}
    case Ex.Step.out_of_stack{}:
      X86.Outcome.out_of_stack{}
    case Ex.Step.trap{}:
      X86.Outcome.trap{}
    case Ex.Step.unsupported{}:
      X86.Outcome.unsupported{}

def X86.batch.loop(f: Nat, s: Ex.State) -> X86.Outcome:
  match f:
    case 0n:
      X86.Outcome.not_done{}
    case 1n+p:
      X86.batch.step(Ex.Exec.step(s), s2 => X86.batch.loop(p, s2))

def X86.batch.loaded(f: Nat, ld: Maybe<&2, El.Loaded>, i: List<&2, Word(8n)>, e: X86.Engine) -> X86.Outcome:
  match ld e:
    case None{} _:
      X86.Outcome.unsupported{}
    case Some{_} X86.Engine{_, _, False{}, _, _}:
      X86.Outcome.refused{}
    case Some{El.Loaded{entry, rsp, mem}} X86.Engine{pages, grows, True{}, calls, bits}:
      X86.batch.loop(f, Ex.State{Ex.Regs.init(entry, rsp), mem, 0n, pages, grows, calls, bits, i, Nil{}, Ex.Mode.batch{}})

def X86.run(f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, e: X86.Engine) -> X86.Outcome:
  X86.batch.loaded(f, El.Elf.load(w, W.U64.one()), i, e)

# Session runner (argc = 2)
# -------------------------

def X86.session.exit_ok(mode: Ex.Mode) -> X86.SessionOutcome:
  match mode:
    case Ex.Mode.session{reqs, _, Some{out}}:
      X86.SessionOutcome.halt{reqs, out}
    case _:
      X86.SessionOutcome.trap{}

def X86.session.exit(is0: Bool, is1: Bool, is2: Bool, mode: Ex.Mode) -> X86.SessionOutcome:
  match is0 is1 is2:
    case True{} _ _:
      X86.session.exit_ok(mode)
    case False{} True{} _:
      X86.SessionOutcome.out_of_memory{}
    case False{} False{} True{}:
      X86.SessionOutcome.no_result{}
    case False{} False{} False{}:
      X86.SessionOutcome.trap{}

def X86.session.step(st: Ex.Step, more: Ex.State -> X86.SessionOutcome) -> X86.SessionOutcome:
  match st:
    case Ex.Step.next{s2}:
      more(s2)
    case Ex.Step.exit{+code, _, mode}:
      X86.session.exit(W.U64.eq(code, W.U64.zero()), W.U64.eq(code, W.U64.one()), W.U64.eq(code, W.U64.from_nat(2n)), mode)
    case Ex.Step.yield{reqs}:
      X86.SessionOutcome.yield{reqs}
    case Ex.Step.out_of_stack{}:
      X86.SessionOutcome.out_of_stack{}
    case Ex.Step.trap{}:
      X86.SessionOutcome.trap{}
    case Ex.Step.unsupported{}:
      X86.SessionOutcome.unsupported{}

def X86.session.loop(f: Nat, s: Ex.State) -> X86.SessionOutcome:
  match f:
    case 0n:
      X86.SessionOutcome.not_done{}
    case 1n+p:
      X86.session.step(Ex.Exec.step(s), s2 => X86.session.loop(p, s2))

def X86.session.sized(ok: Bool, f: Nat, entry: Word(64n), rsp: Word(64n), mem: M.Mem, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, pages: Word(64n), grows: List<&2, Bool>, calls: List<&2, Nat>, bits: List<&2, Bool>) -> X86.SessionOutcome:
  match ok:
    case True{}:
      X86.session.loop(f, Ex.State{Ex.Regs.init(entry, rsp), mem, 0n, pages, grows, calls, bits,
        Ex.Frame.encode(i), Nil{}, Ex.Mode.session{Nil{}, rs, None{}}})
    case False{}:
      X86.SessionOutcome.out_of_memory{}

def X86.session.loaded(f: Nat, ld: Maybe<&2, El.Loaded>, +i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, e: X86.Engine) -> X86.SessionOutcome:
  match ld e:
    case None{} _:
      X86.SessionOutcome.unsupported{}
    case Some{_} X86.Engine{_, _, False{}, _, _}:
      X86.SessionOutcome.refused{}
    case Some{El.Loaded{entry, rsp, mem}} X86.Engine{pages, grows, True{}, calls, bits}:
      X86.session.sized(Ex.Frame.fits(i), f, entry, rsp, mem, i, rs, pages, grows, calls, bits)

def X86.run_session(f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, e: X86.Engine) -> X86.SessionOutcome:
  X86.session.loaded(f, El.Elf.load(w, W.U64.from_nat(2n)), i, rs, e)
