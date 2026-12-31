# The engine: a compile is a turn
# ===============================
#
# A compile starts from nothing (fresh), or it goes on from the last program with what the
# search proposes, when this passes the test (tested). turn_of.bend says the rest.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../impl.bend as En
import ../spec.bend as Sp
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_new.bend as Nw
import ./turn_of.bend as Of
# the proof of a law that is used here
import ./prog_laws.bend as Pr
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./makes.bend as Mk
import ./facts.bend as Fa
import ../../../Compiler/Build/impl.bend as Bd

# the operations after the engine was asked for the homes as have the same book
def asks.same(-O: Data, -L: Data, +as: List<&2, Nt.Home>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, e: Op.Same(O, L, ds, h)) -> Op.Same(O, L, ds, Op.asks(O, L, as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(O, L, Op.asks(O, L, as, h)), Op.book(O, L, h), Op.asks.book(O, L, as, h)) : Sp.Books.same(ds, _)
  e

# From nothing
# ------------

# more requests for objects
def asks.app(-O: Data, -L: Data, as: List<&2, Nt.Home>, +bs: List<&2, Nt.Home>, +h: Op.Ops(O, L)) -> {Op.asks(O, L, as, Op.asks(O, L, bs, h)) == Op.asks(O, L, List.append(&2, Nt.Home, as, bs), h) : Op.Ops(O, L)}:
  match as:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      Equal.cong(Op.Ops(O, L), Op.Ops(O, L), x => Con{Op.Op.made{s, k}, x}, Op.asks(O, L, rest, Op.asks(O, L, bs, h)), Op.asks(O, L, List.append(&2, Nt.Home, rest, bs), h), asks.app(O, L, rest, bs, h))
    case Con{Nt.Home.rt{}, +rest}:
      asks.app(O, L, rest, bs, h)

def asks.more(-O: Data, -L: Data, +as: List<&2, Nt.Home>, +c: Op.Ops(O, L), +h: Op.Ops(O, L), q: Of.Asks(O, L, c, h)) -> Of.Asks(O, L, Op.asks(O, L, as, c), h):
  (+bs, e) = q
  (List.append(&2, Nt.Home, as, bs), (%Equal.sym(Op.Ops(O, L), c, Op.asks(O, L, bs, h), e) : {Op.asks(O, L, as, _) == Op.asks(O, L, List.append(&2, Nt.Home, as, bs), h) : Op.Ops(O, L)}; asks.app(O, L, as, bs, h)))

# the start is no part of the empty program
def none.same(+rt: Ob.Obj, +r0: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, er: {rt == La.Start(r0, f, ds) : Ob.Obj}) -> {En.Link.none(rt) == En.Link.none(r0) : Lk.Linked}:
  %Equal.sym(Ob.Obj, rt, La.Start(r0, f, ds), er) : {En.Link.none(_) == En.Link.none(r0) : Lk.Linked}
  Fa.none.start(r0, Bd.Start.funs(Op.Fresh(f, ds)))

# c: the operations of the engine; h: those before the compile, with the same book
def fresh.of(w: Wk.Walk<En.Engine, Ob.Obj>, +l: Lk.Linked, +n: Op.Seed<Ob.Obj>, +el: {l == En.Link.none(Op.Seed.runtime(Ob.Obj, n)) : Lk.Linked}, +h: Op.Ops(Ob.Obj, Lk.Linked), +c: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj},
  +eb: {Op.book(Ob.Obj, Lk.Linked, c) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ec: Of.Asks(Ob.Obj, Lk.Linked, c, h), q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, c, ds, Ob.Obj.homes(rt, Nil{}))>) -> La.Ends(La.Compiled.walked(w, l, rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  match w:
    case Wk.Walk{_, +hs, +k, +xs, +st}:
      (+as, r1) = q
      (+e, r2) = r1
      (+fair, r3) = r2
      (+prog, had) = r3
      +es = Be.Edits.new(Ob.Obj, xs, hs, Nil{})
      +us = En.Engine.users(st)
      +t = {Tu.Turn{rt, es, us, Nil{}} : Tn.Turn()}
      +g = Op.asks(Ob.Obj, Lk.Linked, as, c)
      +u = G.Reg.edits(Ob.Obj, es, Nil{})
      +ss = Ob.Obj.homes(rt, Nil{})
      +r = {Mk.reached(u, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds, prog) : La.Reached(u, u, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds)}
      Of.ends(En.Link.step(l, rt, es, us, Nil{}), n, h, ds, ts, g, Nil{}, t, hs, k, ss, st,
        Equal.cong(Lk.Linked, Be.LinkOut<Lk.Linked, Lk.Patch>, x => En.Link.step(x, rt, es, us, Nil{}), l, En.Link.none(Op.Seed.runtime(Ob.Obj, n)), el), {==}, e,
        Equal.trans(List<&2, Bk.Def>, Op.book(Ob.Obj, Lk.Linked, Op.asks(Ob.Obj, Lk.Linked, as, c)), Op.book(Ob.Obj, Lk.Linked, c), Op.book(Ob.Obj, Lk.Linked, h), Op.asks.book(Ob.Obj, Lk.Linked, as, c), eb), Unit{}, er, asks.more(Ob.Obj, Lk.Linked, as, c, h, ec),
        +l1 => +os => ((fair, (Mk.makes(es, Nil{}, Nil{}, Unit{}, fair, u, {==}, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds, r), Mk.own(t, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds, er))), (Unit{}, (({==}, (Unit{}, Unit{})), (prog,
          Nw.stay(u, u, hs, ss, n, g, ds, asks.same(Ob.Obj, Lk.Linked, as, c, ds, same), l1, k, os, r, r, had))))))

def fresh(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +c: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +eb: {Op.book(Ob.Obj, Lk.Linked, c) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ec: Of.Asks(Ob.Obj, Lk.Linked, c, h)) ->
  La.Ends(La.Compiled.fresh(Op.run(c, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  fresh.of(La.Engine.walk(n, c, Ob.Obj.homes(rt, Nil{})), En.Link.none(rt), n, none.same(rt, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds, er), h, c, ds, same, ts, rt, er, eb, ec, La.the_walked_program(n, c, ds, same, Ob.Obj.homes(rt, Nil{})))
