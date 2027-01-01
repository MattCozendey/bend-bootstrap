# The module of a program
# =======================

import Base
import ../tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ../../../Compiler/Build/impl.bend as Bd
import ./impl.bend as Bui
import ../../../Compiler/Build/program.bend as Bup

# Laws of the module (Build and Link)
# -----------------------------------

# w is the module of the program of the book ds with the homes hs, for some hs
def Module.of(+n: Nat, +ds: List<&2, Bk.Def>, +w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => Sigma<&2, &2, Bup.Homes.are_ok(~Tune.limits(), n, ds, hs), _ => {Ls.Source.module(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bup.Book.prog(~Tune.limits(), n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}>>

# LAW: a module of the book ds is the module of its program with some homes
law module.prog:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  for +w: List<&2, Word(8n)>
  for e: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  Module.of(n, ds, w)

# LAW: a book has a module of its plain code when its program may use less than 2^32 bytes
# (Session.need): so when it has at most 2^26 - 2^18 nodes in its data form
law module.plain:
  for +ds: List<&2, Bk.Def>
  for few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66846720)) == True{} : Bool}
  exs w: List<&2, Word(8n)>
  {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}

# LAW: the module that ends at once with a status is that of such a program
law module.status:
  for +none: Bool
  {Ls.Source.module(Ss.Status.source(~Tune.layout(), none)) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
