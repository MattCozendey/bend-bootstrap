# The engine: a compile is a turn
# ===============================
#
# A compile starts from nothing (fresh), or it goes on from the last program with what the
# search proposes, when this passes the test (tested). turn_of.bend says the rest.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/numbers.bend as Nb
import ../../../Compiler/Link/proofs/num_reg.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as En
import ../spec.bend as Sp
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_new.bend as Nw
import ./turn_of.bend as Of

def Walk.rank(w: Bd.Walk<En.Engine>) -> Nat:
  match w:
    case Bd.Walk{_, _, k, _, _}:
      k

def Walk.list(w: Bd.Walk<En.Engine>) -> List<&2, Nt.Home>:
  match w:
    case Bd.Walk{_, _, _, ts, _}:
      ts

# the operations after the engine was asked for the homes as have the same book
def asks.same(+as: List<&2, Nt.Home>, +h: Op.Ops(), +ds: List<&2, Bk.Def>, e: Op.Same(ds, h)) -> Op.Same(ds, Op.asks(as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Op.asks(as, h)), Op.book(h), Op.asks.book(as, h)) : Sp.Books.same(ds, _)
  e

# From nothing
# ------------

def none.linked() -> {Lk.Linked.empty() == Tn.Turns.linked(Nil{}) : Lk.Linked}:
  {==}

def walked.is(w: Bd.Walk<En.Engine>, -rt: Ob.Obj, -ss: List<&2, Nt.Home>) -> {En.Compiled.walked(w, rt, ss) ==
  En.Compiled.of(Lk.Linked.step(Lk.Linked.empty(), rt, La.Walk.edits(En.Engine, w)), En.Edits.odd(La.Walk.edits(En.Engine, w), Nil{}), La.Walk.table(En.Engine, w), Walk.rank(w), ss, La.Walk.state(En.Engine, w)) : En.Compiled}:
  match w:
    case Bd.Walk{_, _, _, _, _}:
      {==}

def reached(-g: G.Reg(), -hs: Lk.Homes<Bd.Seen>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, p: La.Program(g, hs, ss, f, ds)) -> La.Reached(g, g, hs, ss, f, ds):
  (_, p1) = p
  (_, p2) = p1
  (_, r) = p2
  r

# c: the operations of the engine; h: those before the compile, with the same book
def fresh.of(+w: Bd.Walk<En.Engine>, +n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj},
  +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}, q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, c, ds, Ob.Obj.homes(rt, Nil{}))>) -> La.Ends(En.Compiled.walked(w, rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  (+as, r1) = q
  (+e, r2) = r1
  (+fair, r3) = r2
  (+prog, had) = r3
  +g = Op.asks(as, c)
  +ss = Ob.Obj.homes(rt, Nil{})
  +es = La.Walk.edits(En.Engine, w)
  +os = En.Edits.odd(es, Nil{})
  +hs = La.Walk.table(En.Engine, w)
  +k = Walk.rank(w)
  +us = {Nil{} : Tn.Turns()}
  +r = {reached(Of.Homes(es, us), hs, ss, Op.Seed.fuel(n), ds, prog) : La.Reached(Of.Homes(es, us), Of.Homes(es, us), hs, ss, Op.Seed.fuel(n), ds)}
  %Equal.sym(En.Compiled, En.Compiled.walked(w, rt, ss), En.Compiled.of(Lk.Linked.step(Lk.Linked.empty(), rt, es), os, hs, k, ss, La.Walk.state(En.Engine, w)), walked.is(w, rt, ss)) : La.Ends(_, n, h, ds, ts)
  %Equal.sym(En.Engine, La.Walk.state(En.Engine, w), Op.run(g, n), e) : La.Ends(En.Compiled.of(Lk.Linked.step(Lk.Linked.empty(), rt, es), os, hs, k, ss, _), n, h, ds, ts)
  %Equal.sym(Lk.Linked, Lk.Linked.empty(), Tn.Turns.linked(Nil{}), none.linked()) : La.Ends(En.Compiled.of(Lk.Linked.step(_, rt, es), os, hs, k, ss, Op.run(g, n)), n, h, ds, ts)
  Of.of(n, h, ds, ts, g, us, rt, es, os, hs, k, Equal.trans(List<&2, Bk.Def>, Op.book(g), Op.book(c), Op.book(h), Op.asks.book(as, c), eb), Unit{}, er,
    (fair, (Unit{}, (Unit{}, (prog, (Nw.odd(es, Nil{}, Nil{}, Unit{}), Nw.stay(Of.Homes(es, us), Of.Homes(es, us), hs, ss, n, g, ds, asks.same(as, c, ds, same), Lk.Step.linked(Of.Step(rt, es, us)), k, os, r, r, had)))))))

def fresh(+n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj}, +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}) ->
  La.Ends(En.Compiled.fresh(Op.run(c, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  fresh.of(La.Engine.walk(n, c, Ob.Obj.homes(rt, Nil{})), n, h, c, ds, same, ts, rt, er, eb, La.the_walked_program(n, c, ds, same, Ob.Obj.homes(rt, Nil{})))
