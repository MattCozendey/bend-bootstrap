# Wasm: the law of README 2.5 for the target of README 3.1
# ========================================================
#
# Targets/shared/target.bend says what Right is. A program that asks for nothing is a session that ends
# in its first turn, so the law is also about it.

import Base
import ../shared/outcome.bend as Oc
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../shared/target.bend as T
import ./Model/impl.bend as Wa
import ../../Incremental/Engine/impl.bend as En
import ../../Incremental/Engine/spec.bend as Is
import ../../Session/Server/spec.bend as Sv
import ../../Session/Server/impl.bend as Ws
import ../../Session/Server/core.bend as Sc
import ../../Session/Server/contract.bend as G
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Build/impl.bend as Bd
import ./Build/impl.bend as Bui

# one fuel is enough for all engines with these pages
def Engine.pages(e: Wa.Wasm.Engine) -> Word(64n):
  match e:
    case Wa.Wasm.Engine{m, _, _, _, _}:
      m

def Engine.is_open.of(gs: List<&2, Bool>, a: Bool, cs: List<&2, Nat>) -> Bool:
  match gs:
    case Nil{}:
      a && Wa.Wasm.holds(cs, Pg.Program.frames())
    case Con{_, _}:
      False{}

# whether the engine grants each grow within its pages, takes the module, and holds
# Program.frames frames at each call
def Engine.is_open(e: Wa.Wasm.Engine) -> Bool:
  match e:
    case Wa.Wasm.Engine{_, gs, a, cs, _}:
      Engine.is_open.of(gs, a, cs)

# whether m pages have the memory that Session.need asks for
def Pages.are_enough(+p: List<&2, Word(8n)>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, ns: List<&2, Nat>, m: Word(64n)) -> Bool:
  Nat.is_le(Sn.Session.need(p, i, rs, ns), Pg.Program.memory(m))

# an engine may run out of memory or of call stack, or refuse the module
def Outcome.is_limit(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.out_of_memory{}:
      True{}
    case Oc.Outcome.out_of_stack{}:
      True{}
    case Oc.Outcome.refused{}:
      True{}
    case _:
      False{}

# the module w is right for the book bytes p
def Right(w: List<&2, Word(8n)>, p: List<&2, Word(8n)>) -> Type:
  T.Right(Wa.Wasm.Engine, Word(64n), e => Engine.pages(e), e => Engine.is_open(e), o => Outcome.is_limit(o),
    q => i => rs => ns => m => Pages.are_enough(q, i, rs, ns, m), f => v => i => rs => e => Wa.Wasm.run_session(f, v, i, rs, e), w, p)

# LAW (README 2.5): what the compiler makes of a book is right
law right:
  for +n: Nat
  for +p: List<&2, Word(8n)>
  Right(Bui.Bytes.build(n, p), p)

# Behavioral incremental and server laws
# --------------------------------------
#
# Alongside incremental_equals_fresh and a_client_has_the_fresh_module (which pin down
# deterministic byte identity), these laws state Right directly for the module that the
# incremental engine and the compile server produce.

# LAW, incremental is right: after any steps xs and a compile, the module that the host puts
# together is right for any small book bytes p whose book ds has the same defs as the final one,
# in whatever order
law incremental_is_right:
  for +o: Bd.Own
  for +n: Nat
  for +xs: List<&2, Is.Step>
  for +p: List<&2, Word(8n)>
  for +ds: List<&2, Bk.Def>
  for +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  for +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}
  for +same: Is.Books.same(ds, Is.Book.steps(xs, Nil{}))
  Right(Is.Session.module(Is.Session.steps(xs, Is.Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}})), p)

# LAW, a client has a right module: a client that has sent any requests, then C, and then any
# others but C, gets a module once a reply is a last part. It is right for any small book bytes p
# whose book ds has the same defs as the book at C, in whatever order; edits after C do not show in it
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
  Right(Sv.Client.module(Sv.Server.replies(t, o, n, List.append(&2, Sv.Bytes(), before, Con{Sv.Compile(), after}))), p)

# The shared engine and server contracts use these operations.

def After(o: Bd.Own, n: Nat, xs: List<&2, Is.Step>) -> T.Bytes():
  Is.Session.module(Is.Session.steps(xs, Is.Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}}))

def Fresh(o: Bd.Own, n: Nat, ds: G.Book()) -> T.Bytes():
  Bui.Book.build(Bui.Own.runtime(o), n, ds)

def Same(_o: Bd.Own, _n: Nat, _ds: G.Book(), a: T.Bytes(), b: T.Bytes()) -> Type:
  {a == b : T.Bytes()}

def Live(t: Nat, o: Bd.Own, n: Nat, q: T.Bytes()) -> Sc.Live:
  Ws.Live.run(t, Ws.Server.open(o, n), q)

def Fast(o: Bd.Own, n: Nat, +ds: G.Book()) -> Bool:
  Maybe.is_some(&2, T.Bytes(), Bui.Book.module(Bui.Own.runtime(o), Bd.Defs.of(ds), Bui.Known.fresh(n, ds)))

def Has(o: Bd.Own, h: Nt.Home, kn: Bd.Known, ds: G.Book()) -> Bool:
  Sv.Program.has(h, Bui.Own.runtime(o), kn, ds)
