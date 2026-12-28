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
import ../../Compiler/Build/impl.bend as Bd
import ../../Compiler/Wasm/Object/impl.bend as Ob
import ../../Compiler/Wasm/proofs/build.bend as Wb
import ../../Compiler/Wasm/proofs/laws.bend as Wl
import ./impl.bend as En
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
import ../../Compiler/Wasm/Build/impl.bend as Bui

# The start of a session
# ----------------------
#
# Each fact is for any runtime. So Bend does not evaluate that of the compiler.

def seed.runtime(+n: Nat, +rt: Ob.Obj) -> {Op.Seed.runtime(Op.Seed{n, rt}) == rt : Ob.Obj}:
  {==}

def seed.fuel(+n: Nat, +rt: Ob.Obj) -> {Op.Seed.fuel(Op.Seed{n, rt}) == n : Nat}:
  {==}

# the engine has no defs, and the host has nothing
def start.module(+xs: Ls.Steps(), +n: Nat, +rt: Ob.Obj) -> {Ls.Module(xs, Op.run(Nil{}, Op.Seed{n, rt}), Tn.Turns.pieces(Nil{}, Nil{})) == Sp.Session.module(Sp.Session.steps(xs, Sp.Session{En.Engine.open(rt, n), Nil{}})) : Se.Bytes()}:
  {==}

def as.list(-a: Se.Bytes(), -b: Se.Bytes(), h: {a == b : Se.Bytes()}) -> {a == b : List<&2, Word(8n)>}:
  h

# FACT: the law, for any runtime that fits into a module
def fresh.good(+rt: Ob.Obj, +n: Nat, +xs: Ls.Steps(), +ds: List<&2, Bk.Def>, +same: Sp.Books.same(ds, Sp.Book.steps(xs, Nil{})), +room: Lc.Room(Op.Seed{n, rt})) -> {Sp.Session.module(Sp.Session.steps(xs, Sp.Session{En.Engine.open(rt, n), Nil{}})) == Bui.Book.build(rt, n, ds) : Se.Bytes()}:
  %start.module(xs, n, rt) : {_ == Bui.Book.build(rt, n, ds) : Se.Bytes()}
  %seed.runtime(n, rt) : {Ls.Module(xs, Op.run(Nil{}, Op.Seed{n, rt}), Tn.Turns.pieces(Nil{}, Nil{})) == Bui.Book.build(_, n, ds) : Se.Bytes()}
  %seed.fuel(n, rt) : {Ls.Module(xs, Op.run(Nil{}, Op.Seed{n, rt}), Tn.Turns.pieces(Nil{}, Nil{})) == Bui.Book.build(Op.Seed.runtime(Op.Seed{n, rt}), _, ds) : Se.Bytes()}
  Ls.steps.good(xs, Op.Seed{n, rt}, Nil{}, ds, Nil{}, Nil{}, room, same, {==})

# Behavioral laws from equality with Book.build
# ---------------------------------------------

def build_of_read(+o: Bd.Own, +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) ->
  {Bui.Book.build(Bui.Own.runtime(o), n, ds) == Bui.Bytes.build.of(o, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p)) : List<&2, Word(8n)>}:
  %Equal.sym(Bool, Bd.Bytes.are_few(p, 0), True{}, few) : {Bui.Book.build(Bui.Own.runtime(o), n, ds) == Bui.Bytes.build.of(o, _, n, Bk.Book.read(p)) : List<&2, Word(8n)>}
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, read) : {Bui.Book.build(Bui.Own.runtime(o), n, ds) == Bui.Bytes.build.of(o, True{}, n, _) : List<&2, Word(8n)>}
  {==}

def bytes_build_is(o: Bd.Own, +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) ->
  {Bui.Book.build(Bui.Own.runtime(o), n, ds) == Bui.Bytes.build(n, p) : List<&2, Word(8n)>}:
  match o:
    case Bd.Own{}:
      Equal.trans(List<&2, Word(8n)>, Bui.Book.build(Bui.Own.runtime(Bd.Own{}), n, ds), Bui.Bytes.build.of(Bd.Own{}, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p)), Bui.Bytes.build(n, p),
        build_of_read(Bd.Own{}, n, p, ds, read, few), Wb.form.build(n, p))

def bytes_module_right(+n: Nat, +p: List<&2, Word(8n)>) -> Sp.Module.Right(Bui.Bytes.build(n, p), p):
  (+f => +i => +rs => +eng => +tr => h => Wl.no_wrong_trace(n, f, p, i, rs, eng, tr, h),
    (Wl.no_other_failure(n, p),
      (Wl.enough_memory(n, p),
        +f => +i => +rs => +eng => Wl.in_subset(n, f, p, i, rs, eng))))

def module_right_of_book_build(+o: Bd.Own, +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool},
  +w: List<&2, Word(8n)>,
  eq: {w == Bui.Book.build(Bui.Own.runtime(o), n, ds) : List<&2, Word(8n)>}) ->
  Sigma<List<&2, Word(8n)>, m => {w == m : List<&2, Word(8n)>} & Sp.Module.Right(m, p)>:
  (Bui.Bytes.build(n, p),
    (Equal.trans(List<&2, Word(8n)>, w, Bui.Book.build(Bui.Own.runtime(o), n, ds), Bui.Bytes.build(n, p), eq, bytes_build_is(o, n, p, ds, read, few)),
      bytes_module_right(n, p)))

# LAW
def Sp.incremental_equals_fresh(o, n, xs, p, ds, read, few, same):
  module_right_of_book_build(o, n, p, ds, read, few,
    Sp.Session.module(Sp.Session.steps(xs, Sp.Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}})),
    as.list(Sp.Session.module(Sp.Session.steps(xs, Sp.Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}})), Bui.Book.build(Bui.Own.runtime(o), n, ds), fresh.good(Bui.Own.runtime(o), n, xs, ds, same, Ro.room(o))))
