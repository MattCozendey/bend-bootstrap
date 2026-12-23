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
# the proof of a law that is used here
import ./prog_laws.bend as Pr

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

def none.linked() -> {Lk.Linked.empty() == Tn.Turns.linked(Nil{}) : Lk.Linked}:
  {==}

# what turn_of.bend asks of a program whose objects the engine has. us: the turns before it
def new.good(+us: Tn.Turns(), +es: List<&2, Lk.Edit>, +os: List<&2, Nt.Home>, +hs: Lk.Homes<Bd.Seen>, +k: Nat, +n: Op.Seed, +g: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, g), +rt: Ob.Obj, fair: E.Fair(es, Tn.Turns.homes(us)), chosen: Tn.Chosen(Of.The(rt, es, Op.run(g, n), os), us), right: Tn.Right(us),
  +prog: La.Program(G.Reg.edits(es, Tn.Turns.homes(us)), hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(n), ds), odd: Tn.Odd(G.Reg.edits(es, Tn.Turns.homes(us)), os), had: La.Had(G.Reg.edits(es, Tn.Turns.homes(us)), Op.run(g, n))) -> Of.Good(n, ds, Op.run(g, n), rt, es, os, hs, k, us):
  +ss = Ob.Obj.homes(rt, Nil{})
  +u = G.Reg.edits(es, Tn.Turns.homes(us))
  +r = {reached(u, hs, ss, Op.Seed.fuel(n), ds, prog) : La.Reached(u, u, hs, ss, Op.Seed.fuel(n), ds)}
  (fair, (chosen, (right, (prog, (odd, Nw.stay(u, u, hs, ss, n, g, ds, same, Lk.Step.linked(Of.Step(rt, es, us)), k, os, r, r, had))))))

# more requests for objects
def asks.app(as: List<&2, Nt.Home>, +bs: List<&2, Nt.Home>, +h: Op.Ops()) -> {Op.asks(as, Op.asks(bs, h)) == Op.asks(List.append(&2, Nt.Home, as, bs), h) : Op.Ops()}:
  match as:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      Equal.cong(Op.Ops(), Op.Ops(), x => Con{Op.Op.made{s, k}, x}, Op.asks(rest, Op.asks(bs, h)), Op.asks(List.append(&2, Nt.Home, rest, bs), h), asks.app(rest, bs, h))
    case Con{Nt.Home.rt{}, +rest}:
      asks.app(rest, bs, h)

def asks.more(+as: List<&2, Nt.Home>, +c: Op.Ops(), +h: Op.Ops(), q: Of.Asks(c, h)) -> Of.Asks(Op.asks(as, c), h):
  (+bs, e) = q
  (List.append(&2, Nt.Home, as, bs), (%Equal.sym(Op.Ops(), c, Op.asks(bs, h), e) : {Op.asks(as, _) == Op.asks(List.append(&2, Nt.Home, as, bs), h) : Op.Ops()}; asks.app(as, bs, h)))

# c: the operations of the engine; h: those before the compile, with the same book
def fresh.of(w: Bd.Walk<En.Engine>, +n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj},
  +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}, +ec: Of.Asks(c, h), q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, c, ds, Ob.Obj.homes(rt, Nil{}))>) -> La.Ends(En.Compiled.walked(w, rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  match w:
    case Bd.Walk{_, +hs, +k, +xs, +st}:
      (+as, r1) = q
      (+e, r2) = r1
      (+fair, r3) = r2
      (+prog, had) = r3
      (Op.asks(as, c), (En.Last{Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Bd.Edits.new(xs, hs, Nil{}))), hs, k, Ob.Obj.homes(rt, Nil{}), En.Edits.odd(Bd.Edits.new(xs, hs, Nil{}), Nil{}), En.Picked.empty()}, (Tn.Turn{rt, Bd.Edits.new(xs, hs, Nil{}), En.Engine.users(st), En.Edits.odd(Bd.Edits.new(xs, hs, Nil{}), Nil{})}, (Nil{},
        Of.out(n, h, ds, ts, Op.asks(as, c), Nil{}, Lk.Linked.empty(), rt, Bd.Edits.new(xs, hs, Nil{}), En.Edits.odd(Bd.Edits.new(xs, hs, Nil{}), Nil{}), hs, k, Ob.Obj.homes(rt, Nil{}), st, none.linked(), {==}, e, Equal.trans(List<&2, Bk.Def>, Op.book(Op.asks(as, c)), Op.book(c), Op.book(h), Op.asks.book(as, c), eb), Unit{}, er, asks.more(as, c, h, ec),
          new.good(Nil{}, Bd.Edits.new(xs, hs, Nil{}), En.Edits.odd(Bd.Edits.new(xs, hs, Nil{}), Nil{}), hs, k, n, Op.asks(as, c), ds, asks.same(as, c, ds, same), rt, fair, Unit{}, Unit{}, prog, Nw.odd(Bd.Edits.new(xs, hs, Nil{}), Nil{}, Nil{}, Unit{}), had))))))

def fresh(+n: Op.Seed, +h: Op.Ops(), +c: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj}, +eb: {Op.book(c) == Op.book(h) : List<&2, Bk.Def>}, +ec: Of.Asks(c, h)) ->
  La.Ends(En.Compiled.fresh(Op.run(c, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  fresh.of(La.Engine.walk(n, c, Ob.Obj.homes(rt, Nil{})), n, h, c, ds, same, ts, rt, er, eb, ec, La.the_walked_program(n, c, ds, same, Ob.Obj.homes(rt, Nil{})))
