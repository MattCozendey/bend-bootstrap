# engine: the incremental law
# ===========================
#
# An incremental build gives the bytes of a fresh compile: what a session did
# before (its edits and their order, its builds, its refinements) never shows in
# the program. The law says nothing about how much work a build does: that is
# measured.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Backend/Native/impl.bend as Nt
import ../impl.bend as Inc
import ./impl.bend as Eng

def Final.without.if(is_k: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match is_k:
    case True{}:
      rest
    case False{}:
      Con{d, rest}

# ds without the defs of the name k
def Final.without(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{+j, T, v, o}, rest}:
      Final.without.if(Sd.Name.is_eq(j, k), Bk.Def{j, T, v, o}, Final.without(rest, k))

def Final.edit(ds: List<&2, Bk.Def>, d: Inc.DefDelta) -> List<&2, Bk.Def>:
  match d:
    case Inc.DefDelta.upsert{Bk.Def{+k, T, v, o}}:
      Con{Bk.Def{k, T, v, o}, Final.without(ds, k)}
    case Inc.DefDelta.remove{k}:
      Final.without(ds, k)

# the book ds after the edits of the commands cmds: no other command changes it
def Final.book(cmds: List<&2, Eng.Engine.Cmd>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match cmds:
    case Nil{}:
      ds
    case Con{Eng.Engine.Cmd.edit{d}, rest}:
      Final.book(rest, Final.edit(ds, d))
    case Con{_, rest}:
      Final.book(rest, ds)

# LAW (incremental), incremental equals fresh: after any commands cmds, a build
# with fuel gives the bytes that a fresh compile with fuel gives of any book ds
# that holds the same defs as the final one, in whatever order
law incremental_build_equals_fresh_compile:
  for +cmds: List<&2, Eng.Engine.Cmd>
  for +fuel: U32
  for +ds: List<&2, Bk.Def>
  for same: @+k: List<&2, Word(8n)> -> {El.Book.get(ds, k) == El.Book.get(Final.book(cmds, []), k) : Maybe<Bk.Def>}
  {Eng.Engine.built(fuel, Eng.Engine.run(cmds, Eng.Engine.empty())) == Nt.Native.compile(fuel, ds) : Maybe<&2, List<&2, Word(8n)>>}
