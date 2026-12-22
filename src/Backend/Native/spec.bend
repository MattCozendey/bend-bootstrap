# native: the trace laws
# ======================
#
# The log of a compile is true and complete: whoever replays it, with nothing
# but Eval, gets the optimized book, and that book is the one that was compiled.
# The rewrites that Trace.replay knows are the steps of Eval; how the optimizer
# picks them, and in which order, is its own business.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ./impl.bend as Nt

# the child n of t: the parts of t that run, from left to right, without the
# types; None{} when t has no such child
def Trace.child(t: Bk.Term, n: Nat) -> Maybe<&2, Bk.Term>:
  match t n:
    case Bk.Term.Ann{x, _} 0n:
      Some{x}
    case Bk.Term.Let{_, v, _} 0n:
      Some{v}
    case Bk.Term.Let{_, _, f} 1n:
      Some{f}
    case Bk.Term.Lam{_, f} 0n:
      Some{f}
    case Bk.Term.App{_, f, _} 0n:
      Some{f}
    case Bk.Term.App{_, _, x} 1n:
      Some{x}
    case Bk.Term.Tup{_, a, _} 0n:
      Some{a}
    case Bk.Term.Tup{_, _, b} 1n:
      Some{b}
    case Bk.Term.Prj{h} 0n:
      Some{h}
    case Bk.Term.Mat{_, h, _} 0n:
      Some{h}
    case Bk.Term.Mat{_, _, m} 1n:
      Some{m}
    case Bk.Term.Rwt{e, _, _} 0n:
      Some{e}
    case Bk.Term.Rwt{_, _, f} 1n:
      Some{f}
    case Bk.Term.Min{a, _} 0n:
      Some{a}
    case Bk.Term.Min{_, b} 1n:
      Some{b}
    case _ _:
      None{}

# t with u as its child n
def Trace.with_child(t: Bk.Term, n: Nat, u: Bk.Term) -> Bk.Term:
  match t n:
    case Bk.Term.Ann{_, T} 0n:
      Bk.Term.Ann{u, T}
    case Bk.Term.Let{q, _, f} 0n:
      Bk.Term.Let{q, u, f}
    case Bk.Term.Let{q, v, _} 1n:
      Bk.Term.Let{q, v, u}
    case Bk.Term.Lam{q, _} 0n:
      Bk.Term.Lam{q, u}
    case Bk.Term.App{q, _, x} 0n:
      Bk.Term.App{q, u, x}
    case Bk.Term.App{q, f, _} 1n:
      Bk.Term.App{q, f, u}
    case Bk.Term.Tup{q, _, b} 0n:
      Bk.Term.Tup{q, u, b}
    case Bk.Term.Tup{q, a, _} 1n:
      Bk.Term.Tup{q, a, u}
    case Bk.Term.Prj{_} 0n:
      Bk.Term.Prj{u}
    case Bk.Term.Mat{k, _, m} 0n:
      Bk.Term.Mat{k, u, m}
    case Bk.Term.Mat{k, h, _} 1n:
      Bk.Term.Mat{k, h, u}
    case Bk.Term.Rwt{_, P, f} 0n:
      Bk.Term.Rwt{u, P, f}
    case Bk.Term.Rwt{e, P, _} 1n:
      Bk.Term.Rwt{e, P, u}
    case Bk.Term.Min{_, b} 0n:
      Bk.Term.Min{u, b}
    case Bk.Term.Min{a, _} 1n:
      Bk.Term.Min{a, u}
    case t2 _:
      t2

def Trace.stepped(r: Maybe<Bk.Term>) -> Maybe<&2, Bk.Term>:
  match r:
    case None{}:
      None{}
    case Some{u}:
      Some{u}

def Trace.put_child(t: Bk.Term, n: Nat, r: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match r:
    case None{}:
      None{}
    case Some{u}:
      Some{Trace.with_child(t, n, u)}

def Trace.down(m: Maybe<&2, Bk.Term>, go: Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match m:
    case None{}:
      None{}
    case Some{u}:
      go(u)

# t after one step of Eval, in the book ds, of the term at path; None{} when no
# term is there, or it has no step
def Trace.step_at(path: List<&2, Nat>, +ds: List<&2, Bk.Def>, +t: Bk.Term) -> Maybe<&2, Bk.Term>:
  match path:
    case Nil{}:
      Trace.stepped(El.Eval.step(ds, t))
    case Con{+n, rest}:
      Trace.put_child(t, n, Trace.down(Trace.child(t, n), u => Trace.step_at(rest, ds, u)))

def Trace.cons(d: Bk.Def, r: Maybe<&2, List<&2, Bk.Def>>) -> Maybe<&2, List<&2, Bk.Def>>:
  match r:
    case None{}:
      None{}
    case Some{ds}:
      Some{Con{d, ds}}

def Trace.with_value(k: List<&2, Word(8n)>, T: Bk.Term, o: Bool, rest: List<&2, Bk.Def>, v: Maybe<&2, Bk.Term>) -> Maybe<&2, List<&2, Bk.Def>>:
  match v:
    case None{}:
      None{}
    case Some{u}:
      Some{Con{Bk.Def{k, T, u, o}, rest}}

# the defs xs of the book ds, after the rewrite at path in the def at position n
def Trace.rewrite(xs: List<&2, Bk.Def>, n: Nat, path: List<&2, Nat>, +ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, Bk.Def>>:
  match xs n:
    case Nil{} _:
      None{}
    case Con{Bk.Def{k, T, v, o}, rest} 0n:
      Trace.with_value(k, T, o, rest, Trace.step_at(path, ds, v))
    case Con{d, rest} 1n+m:
      Trace.cons(d, Trace.rewrite(rest, m, path, ds))

# the book ds after each rewrite of the log, in order; None{} when one of them
# is not possible
def Trace.replay(log: List<&2, Nt.Native.Event>, r: Maybe<&2, List<&2, Bk.Def>>) -> Maybe<&2, List<&2, Bk.Def>>:
  match log r:
    case Nil{} r2:
      r2
    case _ None{}:
      None{}
    case Con{Nt.Native.Event{n, path}, rest} Some{+ds}:
      Trace.replay(rest, Trace.rewrite(ds, n, path, ds))

# LAW (trace), the log is the truth: replaying the log of a compile on its book
# gives exactly the optimized book
law log_replays_to_the_optimized_book:
  for +fuel: U32
  for +ds: List<&2, Bk.Def>
  {Trace.replay(Nt.Native.log(fuel, ds), Some{ds}) == Some{Nt.Native.optimized(fuel, ds)} : Maybe<&2, List<&2, Bk.Def>>}

# LAW (trace), the log is about the real compile: the program compiled from ds is
# the one compiled, with the optimizer off, from the optimized book. So nothing
# is optimized that the log does not show
law nothing_is_optimized_outside_the_log:
  for +fuel: U32
  for +ds: List<&2, Bk.Def>
  {Nt.Native.compile(fuel, ds) == Nt.Native.compile(0, Nt.Native.optimized(fuel, ds)) : Maybe<&2, List<&2, Word(8n)>>}
