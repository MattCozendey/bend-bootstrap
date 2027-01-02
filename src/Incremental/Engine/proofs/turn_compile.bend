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

# the operations after the engine was asked for the homes as have the same book
def asks.same(+as: List<&2, Nt.Home>, +h: Op.Ops(), +ds: List<&2, Bk.Def>, e: Op.Same(ds, h)) -> Op.Same(ds, Op.asks(as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Op.asks(as, h)), Op.book(h), Op.asks.book(as, h)) : Sp.Books.same(ds, _)
  e

# more requests for objects
def asks.app(as: List<&2, Nt.Home>, +bs: List<&2, Nt.Home>, +h: Op.Ops()) -> {Op.asks(as, Op.asks(bs, h)) == Op.asks(List.append(&2, Nt.Home, as, bs), h) : Op.Ops()}:
  match as:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      Equal.cong(Op.Ops(), Op.Ops(), x => Con{Op.Op.made{s, k}, x}, Op.asks(rest, Op.asks(bs, h)), Op.asks(List.append(&2, Nt.Home, rest, bs), h), asks.app(rest, bs, h))
    case Con{Nt.Home.rt{}, +rest}:
      asks.app(rest, bs, h)

def fresh(+n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj}, +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}, +ec: Of.Asks(c, h)) ->
  La.Ends(En.Compiled.fresh(Op.run(c, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  {\{Bui.Walk: _ => +hs => +k => +xs => +st => \{Tuple: +as => \{Tuple: +e => \{Tuple: +fair => \{Tuple: +prog => had => (Op.asks(as, c), (En.Last{Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Bui.Edits.new(xs, hs, Nil{}))), hs, k, Ob.Obj.homes(rt, Nil{}), En.Edits.odd(Bui.Edits.new(xs, hs, Nil{}), Nil{}), En.Picked.empty()}, (Tn.Turn{rt, Bui.Edits.new(xs, hs, Nil{}), En.Engine.users(st), En.Edits.odd(Bui.Edits.new(xs, hs, Nil{}), Nil{})}, (Nil{}, Of.out(n, h, ds, ts, Op.asks(as, c), Nil{}, Lk.Linked.empty(), rt, Bui.Edits.new(xs, hs, Nil{}), En.Edits.odd(Bui.Edits.new(xs, hs, Nil{}), Nil{}), hs, k, Ob.Obj.homes(rt, Nil{}), st, {==}, {==}, e, Equal.trans(List<&2, Bk.Def>, Op.book(Op.asks(as, c)), Op.book(c), Op.book(h), Op.asks.book(as, c), eb), Unit{}, er, {\{Tuple: +bs => e2 => (List.append(&2, Nt.Home, as, bs), (%Equal.sym(Op.Ops(), c, Op.asks(bs, h), e2) : {Op.asks(as, _) == Op.asks(List.append(&2, Nt.Home, as, bs), h) : Op.Ops()}; asks.app(as, bs, h))); \{}} : @q2: Of.Asks(c, h) -> Of.Asks(Op.asks(as, c), h)}(ec), (+ss = Ob.Obj.homes(rt, Nil{}); +u = G.Reg.edits(Bui.Edits.new(xs, hs, Nil{}), Tn.Turns.homes(Nil{})); +r = {{\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => r22 => r22; \{}}; \{}}; \{}} : @p3: La.Program(u, hs, ss, Op.Seed.fuel(n), ds) -> La.Reached(u, u, hs, ss, Op.Seed.fuel(n), ds)}(prog) : La.Reached(u, u, hs, ss, Op.Seed.fuel(n), ds)}; (fair, (Unit{}, (Unit{}, (prog, (Nw.odd(Bui.Edits.new(xs, hs, Nil{}), Nil{}, Nil{}, Unit{}), Nw.stay(u, u, hs, ss, n, Op.asks(as, c), ds, asks.same(as, c, ds, same), Lk.Step.linked(Of.Step(rt, Bui.Edits.new(xs, hs, Nil{}), Nil{})), k, En.Edits.odd(Bui.Edits.new(xs, hs, Nil{}), Nil{}), r, r, had)))))))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @w2: Bui.Walk<En.Engine> -> @q3: Sigma<&2, &2, List<&2, Nt.Home>, as2 => La.Walked(w2, as2, n, c, ds, Ob.Obj.homes(rt, Nil{}))> -> La.Ends(En.Compiled.walked(w2, rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts)}(La.Engine.walk(n, c, Ob.Obj.homes(rt, Nil{})), La.the_walked_program(n, c, ds, same, Ob.Obj.homes(rt, Nil{})))
