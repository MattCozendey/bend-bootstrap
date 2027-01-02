# The engine: a compile is a turn
# ===============================
#
# A compile starts from nothing (fresh), or it goes on from the last program with what the
# search proposes, when this passes the test (tested). turn_of.bend says the rest.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../impl.bend as En
import ../spec.bend as Sp
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_new.bend as Nw
import ./turn_of.bend as Of
# the proof of a law that is used here
import ./prog_laws.bend as Pr
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Compiler/Spirv/Build/proofs/terms.bend as Te

# the operations after the engine was asked for the homes as have the same book
def asks.same(+as: List<&2, Nt.Home>, +h: Op.Ops(), +ds: List<&2, Bk.Def>, e: Op.Same(ds, h)) -> Op.Same(ds, Op.asks(as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Op.asks(as, h)), Op.book(h), Op.asks.book(as, h)) : Sp.Books.same(ds, _)
  e

# more requests for objects
def asks.app(as: List<&2, Nt.Home>, +bs: List<&2, Nt.Home>, +h: Op.Ops()) -> {Op.asks(as, Op.asks(bs, h)) == Op.asks(Te.append.of2(as, bs), h) : Op.Ops()}:
  match as:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      %asks.app(rest, bs, h) : {Con{Op.Op.made{s, k}, Op.asks(rest, Op.asks(bs, h))} == Con{Op.Op.made{s, k}, _} : Op.Ops()}
      {==}
    case Con{Nt.Home.rt{}, +rest}:
      asks.app(rest, bs, h)

def fresh(+n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj}, +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}, +ec: Of.Asks(c, h)) ->
  La.Ends(En.Compiled.fresh(Op.run(c, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  +t2 = Ob.Obj.homes(rt, Nil{})
  {\{Bui.Walk: _ => +hs => +k => +xs => +st => (+t1 = Bui.Edits.new(xs, hs, Nil{}); +t3 = En.Edits.odd(t1, Nil{}); \{Tuple: +as => (+t4 = Op.asks(as, c); \{Tuple: e => \{Tuple: fair => \{Tuple: +prog => had => (t4, (En.Last{Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, t1)), hs, k, t2, t3, En.Picked.empty()}, (Tn.Turn{rt, t1, En.Engine.users(st), t3}, (Nil{}, Of.out(n, h, ds, ts, t4, Nil{}, Lk.Linked.empty(), rt, t1, t3, hs, k, t2, st, {==}, {==}, e, (%eb : {Op.book(t4) == _ : List<&2, Bk.Def>}; Op.asks.book(as, c)), Unit{}, er, {\{Tuple: +bs => e2 => (Te.append.of2(as, bs), (%Equal.sym(Op.Ops(), c, Op.asks(bs, h), e2) : {Op.asks(as, _) == Op.asks(Te.append.of2(as, bs), h) : Op.Ops()}; asks.app(as, bs, h))); \{}} : @q2: Of.Asks(c, h) -> Of.Asks(t4, h)}(ec), (+ss = t2; +u = G.Reg.edits(t1, Tn.Turns.homes(Nil{})); -t5 = La.Reached(u, u, hs, ss, Op.Seed.fuel(n), ds); +r = {{\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => r22 => r22; \{}}; \{}}; \{}} : @p3: La.Program(u, hs, ss, Op.Seed.fuel(n), ds) -> t5}(prog) : t5}; (fair, (Unit{}, (Unit{}, (prog, (Nw.odd(t1, Nil{}, Nil{}, Unit{}), Nw.stay(u, u, hs, ss, n, t4, ds, asks.same(as, c, ds, same), Lk.Step.linked(Of.Step(rt, t1, Nil{})), k, t3, r, r, had)))))))))))); \{}}; \{}}; \{}}); \{}}); \{}} : @w2: Bui.Walk<En.Engine> -> @q3: Sigma<&2, &2, List<&2, Nt.Home>, as2 => La.Walked(w2, as2, n, c, ds, t2)> -> La.Ends(En.Compiled.walked(w2, rt, t2), n, h, ds, ts)}(La.Engine.walk(n, c, t2), La.the_walked_program(n, c, ds, same, t2))
