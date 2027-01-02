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
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./ops.bend as Op
import ./laws.bend as La
import ./turn_lock.bend as Lo
# the proof of a law that is used here
import ./prog_one.bend as Po
import ./prog_laws.bend as Pl
import ../../../Compiler/Wasm/Build/impl.bend as Bui

def walked(+s: Lo.Src, +ds: List<&2, Bk.Def>, +f: Lo.Fits(s, ds), +ss: List<&2, Nt.Home>) -> Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(Lo.Src.engine(s, ss), as, Lo.Src.seed(s), Lo.Src.ops(s), ds, ss)>:
  La.the_walked_program(Lo.Src.seed(s), Lo.Src.ops(s), ds, Lo.fits.same(s, ds, f), ss)

# FACT: the program of the book of s has each home once
def fair(+s: Lo.Src, +ds: List<&2, Bk.Def>, +f: Lo.Fits(s, ds), +ss: List<&2, Nt.Home>) -> E.Fair(La.Walk.edits(Bd.Book, Lo.Src.walk(s, ss)), Nil{}):
  %Lo.edits.same(s, ds, f, ss) : E.Fair(_, Nil{})
  {\{Tuple: _ => \{Tuple: _ => \{Tuple: r => _ => r; \{}}; \{}}; \{}} : @q2: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(Lo.Src.engine(s, ss), as, Lo.Src.seed(s), Lo.Src.ops(s), ds, ss)> -> E.Fair(La.Walk.edits(En.Engine, Lo.Src.engine(s, ss)), Nil{})}(walked(s, ds, f, ss))

# FACT: it is the program of the book ds
def program(+s: Lo.Src, +ds: List<&2, Bk.Def>, +f: Lo.Fits(s, ds), +ss: List<&2, Nt.Home>, +u: Nat, +e: {Op.Seed.fuel(Lo.Src.seed(s)) == u : Nat}) ->
  La.Program(G.Reg.edits(La.Walk.edits(Bd.Book, Lo.Src.walk(s, ss)), Nil{}), La.Walk.table(Bd.Book, Lo.Src.walk(s, ss)), ss, u, ds):
  -t2 = La.Walk.table(Bd.Book, Lo.Src.walk(s, ss))
  -t1 = Lo.Src.engine(s, ss)
  -t4 = La.Walk.table(En.Engine, t1)
  -t3 = G.Reg.edits(La.Walk.edits(En.Engine, t1), Nil{})
  %Lo.edits.same(s, ds, f, ss) : La.Program(G.Reg.edits(_, Nil{}), t2, ss, u, ds)
  %{{\{Tuple: +ns => \{Tuple: +hs => \{Tuple: +k => \{Tuple: +ts => \{Tuple: +as => \{Tuple: e1 => e2 => (%Equal.sym(Bui.Walk<En.Engine>, t1, Bui.Walk{ns, hs, k, ts, Lo.Src.run(s, as)}, e1) : {La.Walk.table(En.Engine, _) == t2 : Lk.Homes<Bui.Seen>}; %Equal.sym(Bui.Walk<Bd.Book>, Lo.Src.walk(s, ss), Bui.Walk{ns, hs, k, ts, Lo.Src.book(s)}, e2) : {La.Walk.table(En.Engine, Bui.Walk{ns, hs, k, ts, Lo.Src.run(s, as)}) == La.Walk.table(Bd.Book, _) : Lk.Homes<Bui.Seen>}; {==}); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @q2: Lo.Both(t1, Lo.Src.walk(s, ss), s) -> {t4 == t2 : Lk.Homes<Bui.Seen>}}(Lo.walk(s, ds, f, ss)) : {t4 == t2 : Lk.Homes<Bui.Seen>}} : La.Program(t3, _, ss, u, ds)
  %e : La.Program(t3, t4, ss, _, ds)
  {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: r => _ => r; \{}}; \{}}; \{}}; \{}} : @q2: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(t1, as, Lo.Src.seed(s), Lo.Src.ops(s), ds, ss)> -> La.Program(t3, t4, ss, Op.Seed.fuel(Lo.Src.seed(s)), ds)}(walked(s, ds, f, ss))

# A fresh compile
# ---------------
#
# Bend would evaluate the code of the start, and the linker, to compare two forms of a program.
# So each step is stated for any runtime r or any homes ss, where it stops at once.

def fresh.edits(+f: Nat, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +r: Ob.Obj) -> {La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.fresh{f, rt, ds}, Ob.Obj.homes(r, Nil{}))) == La.Book.edits(r, Op.Fresh.book(f, ds)) : List<&2, Lk.Edit>}:
  {==}

def fresh.homes(+f: Nat, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +r: Ob.Obj) -> {G.Reg.edits(La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.fresh{f, rt, ds}, Ob.Obj.homes(r, Nil{}))), Nil{}) == La.Book.homes(r, Op.Fresh.book(f, ds)) : G.Reg()}:
  {==}

def fresh.walk(+f: Nat, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>) -> {Lo.Src.walk(Lo.Src.fresh{f, rt, ds}, ss) == Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Defs.of(ds), ss, Op.Fresh.book(f, ds)) : Bui.Walk<Bd.Book>}:
  {==}

def La.the_fresh_program(rt, f, ds):
  +ss = Ob.Obj.homes(La.Start(rt, f, ds), Nil{})
  %fresh.homes(f, rt, ds, La.Start(rt, f, ds)) : La.Program(_, La.Walk.table(Bd.Book, La.Fresh.walk(rt, f, ds)), ss, f, ds)
  %fresh.walk(f, rt, ds, ss) : La.Program(G.Reg.edits(La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.fresh{f, rt, ds}, ss)), Nil{}), La.Walk.table(Bd.Book, _), ss, f, ds)
  program(Lo.Src.fresh{f, rt, ds}, ds, {==}, ss, f, {==})

def La.a_fresh_program_is_new(rt, f, ds):
  %fresh.edits(f, rt, ds, La.Start(rt, f, ds)) : E.Fair(_, Nil{})
  fair(Lo.Src.fresh{f, rt, ds}, ds, {==}, Ob.Obj.homes(La.Start(rt, f, ds), Nil{}))

# Without the optimizer
# ---------------------

# FACT: the homes are those of a fresh compile, when it starts with the same ones
def homes(+s: Lo.Src, +ds: List<&2, Bk.Def>, +f: Lo.Fits(s, ds), +rt: Ob.Obj, +u: Nat, +e: {Op.Seed.fuel(Lo.Src.seed(s)) == u : Nat}) ->
  {G.Reg.edits(La.Walk.edits(Bd.Book, Lo.Src.walk(s, Ob.Obj.homes(La.Start(rt, u, ds), Nil{}))), Nil{}) == La.Fresh.homes(rt, u, ds) : G.Reg()}:
  +ss = Ob.Obj.homes(La.Start(rt, u, ds), Nil{})
  La.one_program(u, ds, ss, G.Reg.edits(La.Walk.edits(Bd.Book, Lo.Src.walk(s, ss)), Nil{}), La.Walk.table(Bd.Book, Lo.Src.walk(s, ss)), La.Fresh.homes(rt, u, ds), La.Walk.table(Bd.Book, La.Fresh.walk(rt, u, ds)),
    program(s, ds, f, ss, u, e), La.the_fresh_program(rt, u, ds))

# two steps are compared by their parts, which are written alike
def Step.same(c: Lk.Step, d: Lk.Step) -> Data:
  match c d:
    case Lk.Step{+a1, +a2, +a3, +a4, +a5} Lk.Step{+b1, +b2, +b3, +b4, +b5}:
      K.P2({a1 == b1 : Lk.Linked}, K.P2({a2 == b2 : Lk.Linked}, K.P2({a3 == b3 : List<&2, Lk.Edit>}, K.P2({a4 == b4 : List<&2, Lk.Put>}, {a5 == b5 : Lk.Changes}))))

def step.eq(c: Lk.Step, d: Lk.Step, h: Step.same(c, d)) -> {c == d : Lk.Step}:
  match c d:
    case Lk.Step{+a1, +a2, +a3, +a4, _} Lk.Step{_, +b2, +b3, +b4, +b5}:
      (e1, (e2, (e3, (e4, e5)))) = h
      %e1 : {c == Lk.Step{_, b2, b3, b4, b5} : Lk.Step}
      %e2 : {c == Lk.Step{a1, _, b3, b4, b5} : Lk.Step}
      %e3 : {c == Lk.Step{a1, a2, _, b4, b5} : Lk.Step}
      %e4 : {c == Lk.Step{a1, a2, a3, _, b5} : Lk.Step}
      %e5 : {c == Lk.Step{a1, a2, a3, a4, _} : Lk.Step}
      {==}

def step.of(w: Bui.Walk<Bd.Book>, +rt: Ob.Obj) -> {Bui.Walk.step(w, rt) == Lk.Linked.step(Lk.Linked.empty(), rt, La.Walk.edits(Bd.Book, w)) : Lk.Step}:
  match w:
    case Bui.Walk{+ns, +hs, +k, +ts, +st}:
      %{{==} : {Bui.Edits.new(ts, hs, Nil{}) == La.Walk.edits(Bd.Book, Bui.Walk{ns, hs, k, ts, st}) : List<&2, Lk.Edit>}} : {Bui.Walk.step(w, rt) == Lk.Linked.step(Lk.Linked.empty(), rt, _) : Lk.Step}
      step.eq(Bui.Walk.step(w, rt), Lk.Linked.step(Lk.Linked.empty(), rt, Bui.Edits.new(ts, hs, Nil{})), ({==}, ({==}, ({==}, ({==}, {==})))))

# the runtime rt with its start
def Rt(rt: Ob.Obj, kn: Bd.Known) -> Ob.Obj:
  Lk.Runtime.with(rt, Bd.Start.funs(kn))

def start.is(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> {Rt(En.Engine.runtime(Op.run(h, n)), Bd.Known.plain(En.Engine.known(Op.run(h, n)))) == La.Start(Op.Seed.runtime(n), 0n, ds) : Ob.Obj}:
  La.the_plain_start(n, h, ds, e)

def plain.step(+n: Op.Seed, +h: Op.Ops(), +q: Ob.Obj, +e: {Rt(En.Engine.runtime(Op.run(h, n)), Bd.Known.plain(En.Engine.known(Op.run(h, n)))) == q : Ob.Obj}) ->
  {Bui.Book.step(En.Engine.runtime(Op.run(h, n)), En.Engine.defs(Op.run(h, n)), Bd.Known.plain(En.Engine.known(Op.run(h, n)))) == Lk.Linked.step(Lk.Linked.empty(), q, La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.bare{n, h}, Ob.Obj.homes(q, Nil{})))) : Lk.Step}:
  +t4 = Bd.Known.plain(En.Engine.known(Op.run(h, n)))
  +t2 = En.Engine.defs(Op.run(h, n))
  +rt = En.Engine.runtime(Op.run(h, n))
  +dt = t2
  +kn = t4
  -t3 = Bui.Book.step(rt, dt, kn)
  +t1 = Ob.Obj.homes(Rt(rt, kn), Nil{})
  +w = Bui.Program.walk(~Bd.Book, ~Bui.Book.get, dt, t1, Bd.Book{dt, kn})
  %e : {t3 == Lk.Linked.step(Lk.Linked.empty(), _, La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.bare{n, h}, Ob.Obj.homes(_, Nil{})))) : Lk.Step}
  %{{==} : {Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t2, t1, Bd.Book{t2, t4}) == Lo.Src.walk(Lo.Src.bare{n, h}, t1) : Bui.Walk<Bd.Book>}} : {t3 == Lk.Linked.step(Lk.Linked.empty(), Rt(rt, kn), La.Walk.edits(Bd.Book, _)) : Lk.Step}
  %step.of(w, Rt(rt, kn)) : {t3 == _ : Lk.Step}
  {==}

def La.the_plain_program(n, h, ds, same):
  +e = {same : Op.Same(ds, h)}
  +q = La.Start(Op.Seed.runtime(n), 0n, ds)
  (La.Walk.edits(Bd.Book, Lo.Src.walk(Lo.Src.bare{n, h}, Ob.Obj.homes(q, Nil{}))),
    (plain.step(n, h, q, start.is(n, h, ds, e)),
      (fair(Lo.Src.bare{n, h}, ds, e, Ob.Obj.homes(q, Nil{})), homes(Lo.Src.bare{n, h}, ds, e, Op.Seed.runtime(n), 0n, {==}))))
