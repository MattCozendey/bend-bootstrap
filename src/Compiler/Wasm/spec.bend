# compiler: the laws of README 2.5
# =================================
#
# They hold for every program, not only for the ones that the kernel accepts
# (README 2.5), and all but enough_memory on every engine (Wasm.Engine:
# what an engine decides that the spec leaves open). Wasm.run is the Bend
# version of WASM's meaning (3.1), Program.gives what a program gives by
# the Bend version of Eval (2.2 and 1.3), Program.need the memory F
# that 3.1 grants it, and Program.frames the frames that its
# call stack may hold.

import Base
import ../../Book/impl.bend as Bk
import ../../Wasm/impl.bend as Wa
import ../../Program/impl.bend as Pg
import ../../Session/spec.bend as Sp
import ../../Incremental/Engine/impl.bend as En
import ../../Incremental/Engine/spec.bend as Is
import ../../Session/Server/spec.bend as Sv
import ../Build/impl.bend as Bd
import ./impl.bend as C
import ./Build/impl.bend as Bui

# LAW (README 2.5), no wrong result: a result that the compiled program
# gives is the one that Eval gives
law no_wrong_result:
  for +f: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +eng: Wa.Wasm.Engine
  for +o: List<&2, Word(8n)>
  for e: {Wa.Wasm.run(f, C.Compiler.compile(p), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
  exs n: Nat
  {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}

# LAW (README 2.5), no other failure: when Eval gives a result, the compiled
# program gives it, runs out of memory or of call stack, or the engine
# refuses its module, on an engine of m pages, in one fuel f for all the
# engine's other choices: its answers gs to grows, whether it accepts the
# module (a), its answers cs to calls, and its bits x; so on each engine,
# also one whose answers never end (Wasm.Engine)
law no_other_failure:
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +o: List<&2, Word(8n)>
  for +m: Word(64n)
  for e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  exs f: Nat
  for +gs: List<&2, Bool>
  for +a: Bool
  for +cs: List<&2, Nat>
  for +x: List<&2, Bool>
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}

# LAW (README 2.5), enough memory: with the memory that
# Program.need asks, on an engine that grants each grow within m pages,
# accepts the module, and holds Program.frames frames at each call
# (Wasm.holds), the compiled program gives the result that Eval gives, in
# one fuel f for all such answers cs to calls and bits x
law enough_memory:
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +o: List<&2, Word(8n)>
  for +m: Word(64n)
  for e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  for big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
  exs f: Nat
  for +cs: List<&2, Nat>
  for deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool}
  for +x: List<&2, Bool>
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, [], True{}, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}

# LAW (README 2.5), in the subset: the compiled program, on every
# input and engine, is never outside the part of WASM that Wasm.run covers
# (1.6), which is all that its trust covers
law in_subset:
  for +f: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +eng: Wa.Wasm.Engine
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}

# Sessions
# --------
#
# The same laws for a program that runs for many turns (src/Session/spec.bend says what
# each one is), for each amount of optimization n, so also for Compiler.fuel()

law no_wrong_trace:
  for +n: Nat
  Sp.Session.NoWrongTrace(p => Bui.Bytes.build(n, p))

law no_other_failure_in_sessions:
  for +n: Nat
  Sp.Session.NoOtherFailure(p => Bui.Bytes.build(n, p))

law enough_memory_in_sessions:
  for +n: Nat
  Sp.Session.EnoughMemory(p => Bui.Bytes.build(n, p))

law in_subset_in_sessions:
  for +n: Nat
  Sp.Session.InSubset(p => Bui.Bytes.build(n, p))

# Behavioral incremental and server laws
# --------------------------------------
#
# Alongside incremental_equals_fresh and a_client_has_the_fresh_module (which pin down
# deterministic byte identity), these laws state the four session laws (README 2.5) directly
# for the module produced by the incremental engine and the compile server.

# LAW, incremental is right: after any steps xs and a compile, the module that the host puts
# together satisfies all four session laws (README 2.5) for any small book bytes p whose book ds
# has the same defs as the final one, in whatever order
law incremental_is_right:
  for +o: Bd.Own
  for +n: Nat
  for +xs: List<&2, Is.Step>
  for +p: List<&2, Word(8n)>
  for +ds: List<&2, Bk.Def>
  for +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  for +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}
  for +same: Is.Books.same(ds, Is.Book.steps(xs, Nil{}))
  Sp.Module.Right(Is.Session.module(Is.Session.steps(xs, Is.Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}})), p)

# LAW, a client has a right module: a client that has sent any requests, then C, and then any
# others but C, gets a module once a reply is a last part that satisfies all four session laws
# (README 2.5) for any small book bytes p whose book ds has the same defs as the book at C,
# in whatever order; edits after C do not show in it
law a_client_has_a_right_module:
  for +o: Bd.Own
  for +n: Nat
  for +t: Nat
  for +before: List<&2, Sv.Bytes()>
  for +after: List<&2, Sv.Bytes()>
  for +p: Sv.Bytes()
  for +ds: Sv.Book()
  for once: {Sv.Requests.have_compile(after) == False{} : Bool}
  for done: {Sv.Replies.are_done(Sv.Server.replies(t, o, n, List.append(&2, Sv.Bytes(), before, Con{Sv.Compile(), after}))) == True{} : Bool}
  for small: {Sv.Replies.are_small(Sv.Server.replies(t, o, n, List.append(&2, Sv.Bytes(), before, Con{Sv.Compile(), after}))) == True{} : Bool}
  for +read: {Bk.Book.read(p) == Some{ds} : Maybe<Sv.Book()>}
  for +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}
  for +same: Is.Books.same(ds, Sv.Requests.book(before, Nil{}))
  Sp.Module.Right(Sv.Client.module(Sv.Server.replies(t, o, n, List.append(&2, Sv.Bytes(), before, Con{Sv.Compile(), after}))), p)
