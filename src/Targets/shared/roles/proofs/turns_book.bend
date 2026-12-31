# The program of a book says what the session of the book says
# ============================================================
#
# The premises Sound and Complete of turns_ends.bend, for the program that Build makes of the book p.

import Base
import ../../target.bend as T
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/proofs/core.bend as Co
import ./turns_ends.bend as E

# LAW: what the program says, the session says
def book.sound(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> E.Sound(Pr.Book.prog(~limits, n, ds, hs), p):
  +i => +rs => +tr => +m => +h => %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, read) : Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(_, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>;
    Co.flow.eval(~limits, n, ds, hs, ok, i, rs, tr, m, h)

# LAW: what the session says, the program says
def book.complete(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> E.Complete(Pr.Book.prog(~limits, n, ds, hs), p):
  +i => +rs => +tr => +ns => h => Co.eval.flow(~limits, n, ds, hs, ok, i, rs, ns, tr, (%read : {Sn.Session.gives.of(_, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h))
