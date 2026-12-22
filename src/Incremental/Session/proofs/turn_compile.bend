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
import ../../../Compiler/Link/proofs/num_edit.bend as E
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

def reached(-g: G.Reg(), -hs: Lk.Homes<Bd.Seen>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, p: La.Program(g, hs, ss, f, ds)) -> La.Reached(g, g, hs, ss, f, ds):
  (_, p1) = p
  (_, p2) = p1
  (_, r) = p2
  r

# c: the operations of the engine; h: those before the compile, with the same book. l0, us, os
# and ss are the empty program, no turns, and so on; but Bend goes through the linker when it
# knows them
def fresh.at(+l0: Lk.Linked, +us: Tn.Turns(), +es: List<&2, Lk.Edit>, +os: List<&2, Nt.Home>, +ss: List<&2, Nt.Home>, +hs: Lk.Homes<Bd.Seen>, +k: Nat, +st: En.Engine, +as: List<&2, Nt.Home>, +n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj,
  +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj}, +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}, +el: {l0 == Tn.Turns.linked(us) : Lk.Linked}, +ea: La.After(us, ts), +odd: Tn.Odd(G.Reg.edits(es, Tn.Turns.homes(us)), os), +chosen: Tn.Chosen(Of.The(rt, es, Op.run(Op.asks(as, c), n), os), us), +right: Tn.Right(us), +eh: {ss == Ob.Obj.homes(rt, Nil{}) : List<&2, Nt.Home>},
  +e: {st == Op.run(Op.asks(as, c), n) : En.Engine}, +fair: E.Fair(es, Tn.Turns.homes(us)), +prog: La.Program(G.Reg.edits(es, Tn.Turns.homes(us)), hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(n), ds), had: La.Had(G.Reg.edits(es, Tn.Turns.homes(us)), Op.run(Op.asks(as, c), n))) ->
  La.Ends(En.Compiled.of(Lk.Linked.step(l0, rt, es), os, hs, k, ss, st), n, h, ds, ts):
  +g = Op.asks(as, c)
  +u = G.Reg.edits(es, Tn.Turns.homes(us))
  +r = {reached(u, hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(n), ds, prog) : La.Reached(u, u, hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(n), ds)}
  %Equal.sym(En.Engine, st, Op.run(g, n), e) : La.Ends(En.Compiled.of(Lk.Linked.step(l0, rt, es), os, hs, k, ss, _), n, h, ds, ts)
  %Equal.sym(Lk.Linked, l0, Tn.Turns.linked(us), el) : La.Ends(En.Compiled.of(Lk.Linked.step(_, rt, es), os, hs, k, ss, Op.run(g, n)), n, h, ds, ts)
  %Equal.sym(List<&2, Nt.Home>, ss, Ob.Obj.homes(rt, Nil{}), eh) : La.Ends(En.Compiled.of(Lk.Linked.step(Tn.Turns.linked(us), rt, es), os, hs, k, _, Op.run(g, n)), n, h, ds, ts)
  Of.of(n, h, ds, ts, g, us, rt, es, os, hs, k, Equal.trans(List<&2, Bk.Def>, Op.book(g), Op.book(c), Op.book(h), Op.asks.book(as, c), eb), ea, er,
    (fair, (chosen, (right, (prog, (odd, Nw.stay(u, u, hs, Ob.Obj.homes(rt, Nil{}), n, g, ds, asks.same(as, c, ds, same), Lk.Step.linked(Of.Step(rt, es, us)), k, os, r, r, had)))))))

def fresh.of(w: Bd.Walk<En.Engine>, +n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj},
  +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}, q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, c, ds, Ob.Obj.homes(rt, Nil{}))>) -> La.Ends(En.Compiled.walked(w, rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  match w:
    case Bd.Walk{_, +hs, +k, +xs, +st}:
      (+as, r1) = q
      (+e, r2) = r1
      (+fair, r3) = r2
      (+prog, had) = r3
      +es = Bd.Edits.new(xs, hs, Nil{})
      fresh.at(Lk.Linked.empty(), Nil{}, es, En.Edits.odd(es, Nil{}), Ob.Obj.homes(rt, Nil{}), hs, k, st, as, n, h, c, ds, same, ts, rt, er, eb, {==}, Unit{}, Nw.odd(es, Nil{}, Nil{}, Unit{}), Unit{}, Unit{}, {==}, e, fair, prog, had)

def fresh(+n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj}, +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}) ->
  La.Ends(En.Compiled.fresh(Op.run(c, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  fresh.of(La.Engine.walk(n, c, Ob.Obj.homes(rt, Nil{})), n, h, c, ds, same, ts, rt, er, eb, La.the_walked_program(n, c, ds, same, Ob.Obj.homes(rt, Nil{})))
