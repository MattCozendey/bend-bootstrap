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
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_reg.bend as G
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
import ../core.bend as Co

# the operations after the engine was asked for the homes as have the same book
def asks.same(-O: Data, -L: Data, +as: List<&2, Nt.Home>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, e: Op.Same(O, L, ds, h)) -> Op.Same(O, L, ds, Op.asks(O, L, as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(O, L, Op.asks(O, L, as, h)), Op.book(O, L, h), Op.asks.book(O, L, as, h)) : Sp.Books.same(ds, _)
  e

# From nothing
# ------------

def reached(-g: G.Reg(), -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, p: La.Program(g, hs, ss, f, ds)) -> La.Reached(g, g, hs, ss, f, ds):
  (_, p1) = p
  (_, p2) = p1
  (_, r) = p2
  r

def none.linked(-rt: Ob.Obj) -> {En.Link.none(rt) == Tn.Turns.linked(Nil{}) : Lk.Linked}:
  {==}

# what turn_of.bend asks of a program whose objects the engine has. us: the turns before it
def new.good(+us: Tn.Turns(), +es: List<&2, Lk.Edit>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, g), +rt: Ob.Obj, fair: E.Fair(es, Tn.Turns.homes(us)), chosen: Tn.Chosen(Of.The(rt, es, Op.run(g, n), os), us), right: Tn.Right(us),
  +prog: La.Program(G.Reg.edits(es, Tn.Turns.homes(us)), hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(Ob.Obj, n), ds), odd: Tn.Odd(G.Reg.edits(es, Tn.Turns.homes(us)), os), had: La.Had(G.Reg.edits(es, Tn.Turns.homes(us)), Op.run(g, n))) -> Of.Good(n, ds, Op.run(g, n), rt, es, os, hs, k, us):
  +ss = Ob.Obj.homes(rt, Nil{})
  +u = G.Reg.edits(es, Tn.Turns.homes(us))
  +r = {reached(u, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds, prog) : La.Reached(u, u, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds)}
  (fair, (chosen, (right, (prog, (odd, Nw.stay(u, u, hs, ss, n, g, ds, same, Lk.Step.linked(Of.Step(rt, es, us)), k, os, r, r, had))))))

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

# c: the operations of the engine; h: those before the compile, with the same book
def fresh.of(w: Wk.Walk<En.Engine, Ob.Obj>, +l: Lk.Linked, +el: {l == Tn.Turns.linked(Nil{}) : Lk.Linked}, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +c: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj},
  +eb: {Op.book(Ob.Obj, Lk.Linked, c) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ec: Of.Asks(Ob.Obj, Lk.Linked, c, h), q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, c, ds, Ob.Obj.homes(rt, Nil{}))>) -> La.Ends(La.Compiled.walked(w, l, rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  match w:
    case Wk.Walk{_, +hs, +k, +xs, +st}:
      (+as, r1) = q
      (+e, r2) = r1
      (+fair, r3) = r2
      (+prog, had) = r3
      Of.ends(n, h, ds, ts, Op.asks(Ob.Obj, Lk.Linked, as, c), Nil{}, l, rt, Be.Edits.new(~Ob.Obj, ~Lk.Edit, ~(h => o => p => Lk.Edit{h, o, p}), xs, hs, Nil{}), Nil{}, hs, k, Ob.Obj.homes(rt, Nil{}), st, el, {==}, e, Equal.trans(List<&2, Bk.Def>, Op.book(Ob.Obj, Lk.Linked, Op.asks(Ob.Obj, Lk.Linked, as, c)), Op.book(Ob.Obj, Lk.Linked, c), Op.book(Ob.Obj, Lk.Linked, h), Op.asks.book(Ob.Obj, Lk.Linked, as, c), eb), Unit{}, er, asks.more(Ob.Obj, Lk.Linked, as, c, h, ec),
        new.good(Nil{}, Be.Edits.new(~Ob.Obj, ~Lk.Edit, ~(h => o => p => Lk.Edit{h, o, p}), xs, hs, Nil{}), En.Edits.odd(Be.Edits.new(~Ob.Obj, ~Lk.Edit, ~(h => o => p => Lk.Edit{h, o, p}), xs, hs, Nil{}), Nil{}), hs, k, n, Op.asks(Ob.Obj, Lk.Linked, as, c), ds, asks.same(Ob.Obj, Lk.Linked, as, c, ds, same), rt, fair, Unit{}, Unit{}, prog, Nw.odd(Be.Edits.new(~Ob.Obj, ~Lk.Edit, ~(h => o => p => Lk.Edit{h, o, p}), xs, hs, Nil{}), Nil{}, Nil{}, Unit{}), had))

def fresh(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +c: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, c), +ts: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +eb: {Op.book(Ob.Obj, Lk.Linked, c) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ec: Of.Asks(Ob.Obj, Lk.Linked, c, h)) ->
  La.Ends(La.Compiled.fresh(Op.run(c, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  fresh.of(La.Engine.walk(n, c, Ob.Obj.homes(rt, Nil{})), En.Link.none(rt), none.linked(rt), n, h, c, ds, same, ts, rt, er, eb, ec, La.the_walked_program(n, c, ds, same, Ob.Obj.homes(rt, Nil{})))
