# engine: the proof of the incremental law
# ========================================
#
# laws.bend has the parts of the law. The law follows from them in session.bend,
# law_compile.bend and law_steps.bend. The imports below bring the proof of each part:
#
#   A  one_module.bend
#   B  host_module.bend, quiet_home.bend
#   C  turn_next.bend, turn_move.bend, turn_plain.bend
#   D  tab_laws.bend
#   E  prog_one.bend, prog_laws.bend, prog_search.bend, prog_test.bend, turn_plain.bend
#   F  turn_homes.bend, all_homes.bend, all_laws.bend
#
# And tab_types.bend: the answer of our solver that the engine keeps is that of a fresh compile.

import Base
import ../../Book/impl.bend as Bk
import ../../Targets/Wasm/Object/impl.bend as Ob
import ./impl.bend as En
import ../../Targets/Wasm/spec.bend as Wa
import ../../Session/Server/contract.bend as G
import ./spec.bend as Sp
import ./proofs/ops.bend as Op
import ./proofs/turns.bend as Tn
import ./proofs/session.bend as Se
import ./proofs/law_compile.bend as Lc
import ./proofs/law_steps.bend as Ls
import ./proofs/room.bend as Ro
import ./proofs/one_module.bend as One
import ./proofs/quiet_home.bend as Quiet
import ./proofs/host_module.bend as Host
import ./proofs/turn_next.bend as Next
import ./proofs/turn_move.bend as Move
import ./proofs/turn_plain.bend as Plain
import ./proofs/tab_laws.bend as Tab
import ./proofs/tab_types.bend as Types
import ./proofs/prog_one.bend as Prog
import ./proofs/prog_laws.bend as Walk
import ./proofs/prog_search.bend as Search
import ./proofs/prog_test.bend as Test
import ./proofs/turn_homes.bend as Homes
import ./proofs/all_homes.bend as New
import ./proofs/all_laws.bend as All
import ../../Targets/Wasm/Build/impl.bend as Bui
import ../../Targets/Wasm/tuning.bend as Tune
import ../../Targets/Wasm/Link/impl.bend as Lk

# The start of a session
# ----------------------
#
# Each fact is for any runtime. So Bend does not evaluate that of the compiler.

def seed.runtime(+n: Nat, +rt: Ob.Obj) -> {Op.Seed.runtime(Ob.Obj, Op.Seed{n, rt}) == rt : Ob.Obj}:
  {==}

def seed.fuel(+n: Nat, +rt: Ob.Obj) -> {Op.Seed.fuel(Ob.Obj, Op.Seed{n, rt}) == n : Nat}:
  {==}

# the engine has no defs, and the host has nothing
def start.module(+xs: Ls.Steps(), +n: Nat, +rt: Ob.Obj) -> {Ls.Module(xs, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, rt}), Tn.Turns.pieces(Nil{}, Nil{})) == Sp.Session.module(Sp.Session.steps(xs, Sp.Session{En.Engine.open(rt, n), Nil{}})) : Se.Bytes()}:
  {==}

def as.list(-a: Se.Bytes(), -b: Se.Bytes(), h: {a == b : Se.Bytes()}) -> {a == b : List<&2, Word(8n)>}:
  h

# FACT: the law, for any runtime that fits into a module
def fresh.good(+rt: Ob.Obj, +n: Nat, +xs: Ls.Steps(), +ds: List<&2, Bk.Def>, +same: Sp.Books.same(ds, Sp.Book.steps(xs, Nil{})), +room: Lc.Room(Op.Seed{n, rt})) -> {Sp.Session.module(Sp.Session.steps(xs, Sp.Session{En.Engine.open(rt, n), Nil{}})) == Bui.Book.build(rt, n, ds) : Se.Bytes()}:
  %start.module(xs, n, rt) : {_ == Bui.Book.build(rt, n, ds) : Se.Bytes()}
  %seed.runtime(n, rt) : {Ls.Module(xs, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, rt}), Tn.Turns.pieces(Nil{}, Nil{})) == Bui.Book.build(_, n, ds) : Se.Bytes()}
  %seed.fuel(n, rt) : {Ls.Module(xs, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, rt}), Tn.Turns.pieces(Nil{}, Nil{})) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, Op.Seed{n, rt}), _, ds) : Se.Bytes()}
  Ls.steps.good(xs, Op.Seed{n, rt}, Nil{}, ds, Nil{}, Nil{}, room, same, {==})

def incremental() -> G.Incremental(~Wa.After, ~Wa.Fresh, ~Wa.Same):
  +o => +n => +xs => +ds => +same =>
  as.list(Sp.Session.module(Sp.Session.steps(xs, Sp.Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}})), Bui.Book.build(Bui.Own.runtime(o), n, ds), fresh.good(Bui.Own.runtime(o), n, xs, ds, same, Ro.room(o)))

# LAW
def Sp.incremental_equals_fresh(o, n, xs, ds, same):
  incremental()(o, n, xs, ds, same)
