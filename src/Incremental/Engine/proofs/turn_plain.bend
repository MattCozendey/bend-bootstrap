# The engine: programs from a book that does not change
# =====================================================
#
# What holds of the walk of an engine (La.the_walked_program) holds of these too, by
# turn_lock.bend: a fresh compile finds the program of its book, and has each home once. An
# engine without the optimizer does the same, and there is only one such program.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./ops.bend as Op
import ./laws.bend as La
import ./link_laws.bend as Li
import ./turn_lock.bend as Lo
# the proof of a law that is used here
import ./prog_one.bend as Po
import ./prog_laws.bend as Pl
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu

def fair.of(-w: Wk.Walk<En.Engine, Ob.Obj>, -n: Op.Seed<Ob.Obj>, -h: Op.Ops(Ob.Obj, Lk.Linked), -ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, h, ds, ss)>) -> Tu.Fair(Ob.Obj, La.Walk.edits(En.Engine, w), Nil{}):
  (_, r1) = q
  (_, r2) = r1
  (r, _) = r2
  r

def program.of(-w: Wk.Walk<En.Engine, Ob.Obj>, -n: Op.Seed<Ob.Obj>, -h: Op.Ops(Ob.Obj, Lk.Linked), -ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, h, ds, ss)>) ->
  La.Program(G.Reg.edits(Ob.Obj, La.Walk.edits(En.Engine, w), Nil{}), La.Walk.table(Ob.Obj, En.Engine, w), ss, Op.Seed.fuel(Ob.Obj, n), ds):
  (_, r1) = q
  (_, r2) = r1
  (_, r3) = r2
  (r, _) = r3
  r

def walked(+s: Lo.Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Lo.Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +ss: List<&2, Nt.Home>) -> Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(Lo.Src.engine(s, ss), as, Lo.Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s), Lo.Src.ops(Ob.Obj, Ob.Obj, Lk.Linked, s), ds, ss)>:
  La.the_walked_program(Lo.Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s), Lo.Src.ops(Ob.Obj, Ob.Obj, Lk.Linked, s), ds, Lo.fits.same(Ob.Obj, Ob.Obj, Lk.Linked, s, ds, f), ss)

# FACT: the program of the book of s has each home once
def fair(+s: Lo.Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Lo.Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +ss: List<&2, Nt.Home>) -> Tu.Fair(Ob.Obj, La.Walk.edits(Bd.Book, Lo.Src.walk(s, ss)), Nil{}):
  %Lo.edits.same(s, ds, f, ss) : Tu.Fair(Ob.Obj, _, Nil{})
  fair.of(Lo.Src.engine(s, ss), Lo.Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s), Lo.Src.ops(Ob.Obj, Ob.Obj, Lk.Linked, s), ds, ss, walked(s, ds, f, ss))

# FACT: it is the program of the book ds
def program(+s: Lo.Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Lo.Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +ss: List<&2, Nt.Home>, +u: Nat, +e: {Op.Seed.fuel(Ob.Obj, Lo.Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s)) == u : Nat}) ->
  La.Program(G.Reg.edits(Ob.Obj, La.Walk.edits(Bd.Book, Lo.Src.walk(s, ss)), Nil{}), La.Walk.table(Ob.Obj, Bd.Book, Lo.Src.walk(s, ss)), ss, u, ds):
  %Lo.edits.same(s, ds, f, ss) : La.Program(G.Reg.edits(Ob.Obj, _, Nil{}), La.Walk.table(Ob.Obj, Bd.Book, Lo.Src.walk(s, ss)), ss, u, ds)
  %Lo.table.same(s, ds, f, ss) : La.Program(G.Reg.edits(Ob.Obj, La.Walk.edits(En.Engine, Lo.Src.engine(s, ss)), Nil{}), _, ss, u, ds)
  %e : La.Program(G.Reg.edits(Ob.Obj, La.Walk.edits(En.Engine, Lo.Src.engine(s, ss)), Nil{}), La.Walk.table(Ob.Obj, En.Engine, Lo.Src.engine(s, ss)), ss, _, ds)
  program.of(Lo.Src.engine(s, ss), Lo.Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s), Lo.Src.ops(Ob.Obj, Ob.Obj, Lk.Linked, s), ds, ss, walked(s, ds, f, ss))

# A fresh compile
# ---------------
#
# Bend would evaluate the code of the start, and the linker, to compare two forms of a program.
# So each step is stated for any runtime r or any homes ss, where it stops at once.

def fresh.edits(+f: Nat, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +r: Ob.Obj) -> {La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.fresh{f, rt, ds}, Ob.Obj.homes(r, Nil{}))) == La.Book.edits(r, Op.Fresh.book(f, ds)) : List<&2, Be.Edit<Ob.Obj>>}:
  {==}

def fresh.homes(+f: Nat, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +r: Ob.Obj) -> {G.Reg.edits(Ob.Obj, La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.fresh{f, rt, ds}, Ob.Obj.homes(r, Nil{}))), Nil{}) == La.Book.homes(r, Op.Fresh.book(f, ds)) : G.Reg(Ob.Obj)}:
  {==}

def fresh.walk(+f: Nat, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>) -> {Lo.Src.walk(Lo.Src.fresh{f, rt, ds}, ss) == Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), ss, Op.Fresh.book(f, ds)) : Wk.Walk<Bd.Book, Ob.Obj>}:
  {==}

def La.the_fresh_program(rt, f, ds):
  +ss = Ob.Obj.homes(La.Start(rt, f, ds), Nil{})
  %fresh.homes(f, rt, ds, La.Start(rt, f, ds)) : La.Program(_, La.Walk.table(Ob.Obj, Bd.Book, La.Fresh.walk(rt, f, ds)), ss, f, ds)
  %fresh.walk(f, rt, ds, ss) : La.Program(G.Reg.edits(Ob.Obj, La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.fresh{f, rt, ds}, ss)), Nil{}), La.Walk.table(Ob.Obj, Bd.Book, _), ss, f, ds)
  program(Lo.Src.fresh{f, rt, ds}, ds, {==}, ss, f, {==})

def La.a_fresh_program_is_new(rt, f, ds):
  %fresh.edits(f, rt, ds, La.Start(rt, f, ds)) : Tu.Fair(Ob.Obj, _, Nil{})
  fair(Lo.Src.fresh{f, rt, ds}, ds, {==}, Ob.Obj.homes(La.Start(rt, f, ds), Nil{}))

# Without the optimizer
# ---------------------

# FACT: the homes are those of a fresh compile, when it starts with the same ones
def homes(+s: Lo.Src<Ob.Obj, Ob.Obj, Lk.Linked>, +ds: List<&2, Bk.Def>, +f: Lo.Fits(Ob.Obj, Ob.Obj, Lk.Linked, s, ds), +rt: Ob.Obj, +u: Nat, +e: {Op.Seed.fuel(Ob.Obj, Lo.Src.seed(Ob.Obj, Ob.Obj, Lk.Linked, s)) == u : Nat}) ->
  {G.Reg.edits(Ob.Obj, La.Walk.edits(Bd.Book, Lo.Src.walk(s, Ob.Obj.homes(La.Start(rt, u, ds), Nil{}))), Nil{}) == La.Fresh.homes(rt, u, ds) : G.Reg(Ob.Obj)}:
  +ss = Ob.Obj.homes(La.Start(rt, u, ds), Nil{})
  La.one_program(u, ds, ss, G.Reg.edits(Ob.Obj, La.Walk.edits(Bd.Book, Lo.Src.walk(s, ss)), Nil{}), La.Walk.table(Ob.Obj, Bd.Book, Lo.Src.walk(s, ss)), La.Fresh.homes(rt, u, ds), La.Walk.table(Ob.Obj, Bd.Book, La.Fresh.walk(rt, u, ds)),
    program(s, ds, f, ss, u, e), La.the_fresh_program(rt, u, ds))

# two steps are compared by their parts, which are written alike
def Step.same(c: Lk.Step, d: Lk.Step) -> Data:
  match c d:
    case Lk.Step{+a1, +a2, +a3, +a4, +a5} Lk.Step{+b1, +b2, +b3, +b4, +b5}:
      K.P2({a1 == b1 : Lk.Linked}, K.P2({a2 == b2 : Lk.Linked}, K.P2({a3 == b3 : List<&2, Be.Edit<Ob.Obj>>}, K.P2({a4 == b4 : List<&2, Lk.Put>}, {a5 == b5 : Lk.Changes}))))

def step.eq(c: Lk.Step, d: Lk.Step, h: Step.same(c, d)) -> {c == d : Lk.Step}:
  match c d:
    case Lk.Step{+a1, +a2, +a3, +a4, +a5} Lk.Step{+b1, +b2, +b3, +b4, +b5}:
      (e1, (e2, (e3, (e4, e5)))) = h
      %e1 : {Lk.Step{a1, a2, a3, a4, a5} == Lk.Step{_, b2, b3, b4, b5} : Lk.Step}
      %e2 : {Lk.Step{a1, a2, a3, a4, a5} == Lk.Step{a1, _, b3, b4, b5} : Lk.Step}
      %e3 : {Lk.Step{a1, a2, a3, a4, a5} == Lk.Step{a1, a2, _, b4, b5} : Lk.Step}
      %e4 : {Lk.Step{a1, a2, a3, a4, a5} == Lk.Step{a1, a2, a3, _, b5} : Lk.Step}
      %e5 : {Lk.Step{a1, a2, a3, a4, a5} == Lk.Step{a1, a2, a3, a4, _} : Lk.Step}
      {==}

def edits.of(-ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -k: Nat, +ts: List<&2, Nt.Home>, -st: Bd.Book) -> {Bui.Edits.new(ts, hs, Nil{}) == La.Walk.edits(Bd.Book, Wk.Walk{ns, hs, k, ts, st}) : List<&2, Be.Edit<Ob.Obj>>}:
  {==}

def step.of(w: Wk.Walk<Bd.Book, Ob.Obj>, +rt: Ob.Obj) -> {Bui.Walk.step(w, rt) == Lk.Linked.step(Lk.Linked.empty(), rt, La.Walk.edits(Bd.Book, w)) : Lk.Step}:
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      %edits.of(ns, hs, k, ts, st) : {Bui.Walk.step(Wk.Walk{ns, hs, k, ts, st}, rt) == Lk.Linked.step(Lk.Linked.empty(), rt, _) : Lk.Step}
      step.eq(Bui.Walk.step(Wk.Walk{ns, hs, k, ts, st}, rt), Lk.Linked.step(Lk.Linked.empty(), rt, Bui.Edits.new(ts, hs, Nil{})), ({==}, ({==}, ({==}, ({==}, {==})))))

# the runtime rt with its start
def Rt(rt: Ob.Obj, kn: Bd.Known) -> Ob.Obj:
  Lk.Runtime.with(rt, Bd.Start.funs(kn))

def book.step(+rt: Ob.Obj, +dt: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> {Bui.Book.step(rt, dt, kn) == Bui.Walk.step(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, dt, Ob.Obj.homes(Rt(rt, kn), Nil{}), Bd.Book{dt, kn}), Rt(rt, kn)) : Lk.Step}:
  {==}

def bare.walk(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ss: List<&2, Nt.Home>) ->
  {Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, En.Engine.defs(Op.run(h, n)), ss, Bd.Book{En.Engine.defs(Op.run(h, n)), Bd.Known.plain(En.Engine.known(Op.run(h, n)))}) == Lo.Src.walk(Lo.Src.bare{n, h}, ss) : Wk.Walk<Bd.Book, Ob.Obj>}:
  {==}

def start.is(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +e: Op.Same(Ob.Obj, Lk.Linked, ds, h)) -> {Rt(En.Engine.runtime(Op.run(h, n)), Bd.Known.plain(En.Engine.known(Op.run(h, n)))) == La.Start(Op.Seed.runtime(Ob.Obj, n), 0n, ds) : Ob.Obj}:
  La.the_plain_start(n, h, ds, e)

def plain.step(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +q: Ob.Obj, +e: {Rt(En.Engine.runtime(Op.run(h, n)), Bd.Known.plain(En.Engine.known(Op.run(h, n)))) == q : Ob.Obj}) ->
  {Bui.Book.step(En.Engine.runtime(Op.run(h, n)), En.Engine.defs(Op.run(h, n)), Bd.Known.plain(En.Engine.known(Op.run(h, n)))) == Lk.Linked.step(Lk.Linked.empty(), q, La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.bare{n, h}, Ob.Obj.homes(q, Nil{})))) : Lk.Step}:
  +rt = En.Engine.runtime(Op.run(h, n))
  +dt = En.Engine.defs(Op.run(h, n))
  +kn = Bd.Known.plain(En.Engine.known(Op.run(h, n)))
  +w = Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, dt, Ob.Obj.homes(Rt(rt, kn), Nil{}), Bd.Book{dt, kn})
  %e : {Bui.Book.step(rt, dt, kn) == Lk.Linked.step(Lk.Linked.empty(), _, La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.bare{n, h}, Ob.Obj.homes(_, Nil{})))) : Lk.Step}
  %bare.walk(n, h, Ob.Obj.homes(Rt(rt, kn), Nil{})) : {Bui.Book.step(rt, dt, kn) == Lk.Linked.step(Lk.Linked.empty(), Rt(rt, kn), La.Walk.edits(Bd.Book, _)) : Lk.Step}
  Equal.trans(Lk.Step, Bui.Book.step(rt, dt, kn), Bui.Walk.step(w, Rt(rt, kn)), Lk.Linked.step(Lk.Linked.empty(), Rt(rt, kn), La.Walk.edits(Bd.Book, w)), book.step(rt, dt, kn), step.of(w, Rt(rt, kn)))

def Li.the_plain_program(n, h, ds, same):
  +e = {same : Op.Same(Ob.Obj, Lk.Linked, ds, h)}
  +q = La.Start(Op.Seed.runtime(Ob.Obj, n), 0n, ds)
  (La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.bare{n, h}, Ob.Obj.homes(q, Nil{}))),
    (plain.step(n, h, q, start.is(n, h, ds, e)),
      (fair(Lo.Src.bare{n, h}, ds, e, Ob.Obj.homes(q, Nil{})), homes(Lo.Src.bare{n, h}, ds, e, Op.Seed.runtime(Ob.Obj, n), 0n, {==}))))
