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
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./ops.bend as Op
import ./laws.bend as La
import ./link_laws.bend as Li
import ./turn_lock.bend as Lo
# the proof of a law that is used here
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../core.bend as Co
import ../../../Compiler/shared.bend as Cfg
import ../../../Targets/Wasm/tuning.bend as Tune
import ./facts.bend as Fa
import ./prog_laws.bend as Pf
import ./prog_names.bend as Pn
import ./walk_get.bend as Wg

def fair.of(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~emp: R -> L, -w: Wk.Walk<Co.Engine<R, O, L>, O>, -n: Op.Seed<R>, -h: Op.Ops(O, L), -ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, w, as, n, h, ds, ss)>) -> Tu.Fair(O, La.Walk.edits(O, Co.Engine<R, O, L>, w), Nil{}):
  (_, r1) = q
  (_, r2) = r1
  (r, _) = r2
  r

def program.of(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~emp: R -> L, -w: Wk.Walk<Co.Engine<R, O, L>, O>, -n: Op.Seed<R>, -h: Op.Ops(O, L), -ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, w, as, n, h, ds, ss)>) ->
  La.Program(~lim, ~O, ~mk, ~hom, ~nam, G.Reg.edits(O, La.Walk.edits(O, Co.Engine<R, O, L>, w), Nil{}), La.Walk.table(O, Co.Engine<R, O, L>, w), ss, Op.Seed.fuel(R, n), ds):
  (_, r1) = q
  (_, r2) = r1
  (_, r3) = r2
  (r, _) = r3
  r

def walked(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~emp: R -> L, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +s: Lo.Src<R, O, L>, +ds: List<&2, Bk.Def>, +f: Lo.Fits(R, O, L, s, ds), +ss: List<&2, Nt.Home>) -> Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, Lo.Src.engine(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss), as, Lo.Src.seed(R, O, L, s), Lo.Src.ops(R, O, L, s), ds, ss)>:
  La.the_walked_program(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, ~namof, Lo.Src.seed(R, O, L, s), Lo.Src.ops(R, O, L, s), ds, Lo.fits.same(R, O, L, s, ds, f), ss)

# FACT: the program of the book of s has each home once
def fair(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~emp: R -> L, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +s: Lo.Src<R, O, L>, +ds: List<&2, Bk.Def>, +f: Lo.Fits(R, O, L, s, ds), +ss: List<&2, Nt.Home>) -> Tu.Fair(O, La.Walk.edits(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), Nil{}):
  %Lo.edits.same(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ds, f, ss) : Tu.Fair(O, _, Nil{})
  fair.of(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, Lo.Src.engine(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss), Lo.Src.seed(R, O, L, s), Lo.Src.ops(R, O, L, s), ds, ss, walked(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, ~namof, s, ds, f, ss))

# FACT: it is the program of the book ds
def program(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~emp: R -> L, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +s: Lo.Src<R, O, L>, +ds: List<&2, Bk.Def>, +f: Lo.Fits(R, O, L, s, ds), +ss: List<&2, Nt.Home>, +u: Nat, +e: {Op.Seed.fuel(R, Lo.Src.seed(R, O, L, s)) == u : Nat}) ->
  La.Program(~lim, ~O, ~mk, ~hom, ~nam, G.Reg.edits(O, La.Walk.edits(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), Nil{}), La.Walk.table(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), ss, u, ds):
  %Lo.edits.same(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ds, f, ss) : La.Program(~lim, ~O, ~mk, ~hom, ~nam, G.Reg.edits(O, _, Nil{}), La.Walk.table(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), ss, u, ds)
  %Lo.table.same(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ds, f, ss) : La.Program(~lim, ~O, ~mk, ~hom, ~nam, G.Reg.edits(O, La.Walk.edits(O, Co.Engine<R, O, L>, Lo.Src.engine(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), Nil{}), _, ss, u, ds)
  %e : La.Program(~lim, ~O, ~mk, ~hom, ~nam, G.Reg.edits(O, La.Walk.edits(O, Co.Engine<R, O, L>, Lo.Src.engine(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), Nil{}), La.Walk.table(O, Co.Engine<R, O, L>, Lo.Src.engine(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), ss, _, ds)
  program.of(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, Lo.Src.engine(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss), Lo.Src.seed(R, O, L, s), Lo.Src.ops(R, O, L, s), ds, ss, walked(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, ~namof, s, ds, f, ss))

# A fresh compile
# ---------------
#
# Bend would evaluate the code of the start, and the linker, to compare two forms of a program.
# So each step is stated for any runtime r or any homes ss, where it stops at once.

def fresh.edits(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~sth: R -> List<&2, Nt.Home>, ~emp: R -> L, +f: Nat, +rt: R, +ds: List<&2, Bk.Def>, +r: R) -> {La.Walk.edits(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Lo.Src.fresh{f, rt, ds}, sth(r))) == La.Book.edits(~lim, ~R, ~O, ~mk, ~hom, ~sth, r, Op.Fresh.book(~lim, f, ds)) : List<&2, Be.Edit<O>>}:
  {==}

def fresh.homes(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~sth: R -> List<&2, Nt.Home>, ~emp: R -> L, +f: Nat, +rt: R, +ds: List<&2, Bk.Def>, +r: R) -> {G.Reg.edits(O, La.Walk.edits(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Lo.Src.fresh{f, rt, ds}, sth(r))), Nil{}) == La.Book.homes(~lim, ~R, ~O, ~mk, ~hom, ~sth, r, Op.Fresh.book(~lim, f, ds)) : G.Reg(O)}:
  {==}

def fresh.walk(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~emp: R -> L, +f: Nat, +rt: R, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>) -> {Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Lo.Src.fresh{f, rt, ds}, ss) == Wk.Program.walk(~Bd.Book, ~O, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~O, ~mk, u0, u1)), Bd.Defs.of(ds), ss, Op.Fresh.book(~lim, f, ds)) : Wk.Walk<Bd.Book, O>}:
  {==}

def La.the_fresh_program(lim, R, O, L, mk, hom, nam, sth, str, emp, namof, rt, f, ds):
  +ss = sth(La.Start(~lim, ~R, ~O, ~str, rt, f, ds))
  %fresh.homes(~lim, ~R, ~O, ~L, ~mk, ~hom, ~sth, ~emp, f, rt, ds, La.Start(~lim, ~R, ~O, ~str, rt, f, ds)) : La.Program(~lim, ~O, ~mk, ~hom, ~nam, _, La.Walk.table(O, Bd.Book, La.Fresh.walk(~lim, ~R, ~O, ~mk, ~hom, ~sth, ~str, rt, f, ds)), ss, f, ds)
  %fresh.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, f, rt, ds, ss) : La.Program(~lim, ~O, ~mk, ~hom, ~nam, G.Reg.edits(O, La.Walk.edits(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Lo.Src.fresh{f, rt, ds}, ss)), Nil{}), La.Walk.table(O, Bd.Book, _), ss, f, ds)
  program(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, ~namof, Lo.Src.fresh{f, rt, ds}, ds, {==}, ss, f, {==})

def La.a_fresh_program_is_new(lim, R, O, L, mk, hom, nam, sth, str, emp, namof, rt, f, ds):
  %fresh.edits(~lim, ~R, ~O, ~L, ~mk, ~hom, ~sth, ~emp, f, rt, ds, La.Start(~lim, ~R, ~O, ~str, rt, f, ds)) : Tu.Fair(O, _, Nil{})
  fair(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, ~namof, Lo.Src.fresh{f, rt, ds}, ds, {==}, sth(La.Start(~lim, ~R, ~O, ~str, rt, f, ds)))

# Without the optimizer
# ---------------------

# FACT: the homes are those of a fresh compile, when it starts with the same ones
def homes(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~namin: @o: O -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +s: Lo.Src<R, O, L>, +ds: List<&2, Bk.Def>, +f: Lo.Fits(R, O, L, s, ds), +rt: R, +u: Nat, +e: {Op.Seed.fuel(R, Lo.Src.seed(R, O, L, s)) == u : Nat}) ->
  {G.Reg.edits(O, La.Walk.edits(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, sth(La.Start(~lim, ~R, ~O, ~str, rt, u, ds)))), Nil{}) == La.Fresh.homes(~lim, ~R, ~O, ~mk, ~hom, ~sth, ~str, rt, u, ds) : G.Reg(O)}:
  +ss = sth(La.Start(~lim, ~R, ~O, ~str, rt, u, ds))
  La.one_program(~lim, ~O, ~mk, ~hom, ~nam, ~namin, u, ds, ss, G.Reg.edits(O, La.Walk.edits(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), Nil{}), La.Walk.table(O, Bd.Book, Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, s, ss)), La.Fresh.homes(~lim, ~R, ~O, ~mk, ~hom, ~sth, ~str, rt, u, ds), La.Walk.table(O, Bd.Book, La.Fresh.walk(~lim, ~R, ~O, ~mk, ~hom, ~sth, ~str, rt, u, ds)), program(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, ~namof, s, ds, f, ss, u, e), La.the_fresh_program(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~namof, rt, u, ds))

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

def edits.of(-O: Data, -ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<O>>, -k: Nat, +ts: List<&2, Nt.Home>, -st: Bd.Book) -> {Be.Edits.new(O, ts, hs, Nil{}) == La.Walk.edits(O, Bd.Book, Wk.Walk{ns, hs, k, ts, st}) : List<&2, Be.Edit<O>>}:
  {==}

# the edits under their two names, before the linker sees them
def edits.is(+ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>) -> {Bui.Edits.new(ts, hs, Nil{}) == Be.Edits.new(Ob.Obj, ts, hs, Nil{}) : List<&2, Be.Edit<Ob.Obj>>}:
  {==}

def step.of(w: Wk.Walk<Bd.Book, Ob.Obj>, +rt: Ob.Obj) -> {Bui.Walk.step(w, rt) == Lk.Linked.step(Lk.Linked.empty(), rt, La.Walk.edits(Ob.Obj, Bd.Book, w)) : Lk.Step}:
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      %edits.of(Ob.Obj, ns, hs, k, ts, st) : {Bui.Walk.step(Wk.Walk{ns, hs, k, ts, st}, rt) == Lk.Linked.step(Lk.Linked.empty(), rt, _) : Lk.Step}
      %edits.is(ts, hs) : {Bui.Walk.step(Wk.Walk{ns, hs, k, ts, st}, rt) == Lk.Linked.step(Lk.Linked.empty(), rt, _) : Lk.Step}
      step.eq(Bui.Walk.step(Wk.Walk{ns, hs, k, ts, st}, rt), Lk.Linked.step(Lk.Linked.empty(), rt, Bui.Edits.new(ts, hs, Nil{})), ({==}, ({==}, ({==}, ({==}, {==})))))

# the runtime rt with its start
def Rt(~R: Data, ~O: Data, ~str: R -> List<&2, Nt.Fun> -> R, rt: R, kn: Bd.Known) -> R:
  str(rt, Bd.Start.funs(kn))

def book.step(+rt: Ob.Obj, +dt: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> {Bui.Book.step(rt, dt, kn) == Bui.Walk.step(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, dt, Ob.Obj.homes(Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn), Nil{}), Bd.Book{dt, kn}), Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn)) : Lk.Step}:
  {==}

def bare.walk(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~emp: R -> L, +n: Op.Seed<R>, +h: Op.Ops(O, L), +ss: List<&2, Nt.Home>) ->
  {Wk.Program.walk(~Bd.Book, ~O, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~O, ~mk, u0, u1)), Co.Engine.defs(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), ss, Bd.Book{Co.Engine.defs(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), Bd.Known.plain(Co.Engine.known(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)))}) == Lo.Src.walk(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Lo.Src.bare{n, h}, ss) : Wk.Walk<Bd.Book, O>}:
  {==}

def start.is(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, +n: Op.Seed<R>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, +e: Op.Same(O, L, ds, h)) -> {Rt(~R, ~O, ~str, Co.Engine.runtime(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), Bd.Known.plain(Co.Engine.known(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)))) == La.Start(~lim, ~R, ~O, ~str, Op.Seed.runtime(R, n), 0n, ds) : R}:
  La.the_plain_start(~lim, ~R, ~O, ~L, ~mk, ~hom, ~str, ~emp, n, h, ds, e)

# the engine of WASM under its two names, for any state, so that a checker does not run it
def walk.named(+st: En.Engine, +ss: List<&2, Nt.Home>) -> {Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), En.Engine.defs(st), ss, Bd.Book{En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st))}) == Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), Co.Engine.defs(Ob.Obj, Ob.Obj, Lk.Linked, st), ss, Bd.Book{Co.Engine.defs(Ob.Obj, Ob.Obj, Lk.Linked, st), Bd.Known.plain(Co.Engine.known(Ob.Obj, Ob.Obj, Lk.Linked, st))}) : Wk.Walk<Bd.Book, Ob.Obj>}:
  {==}

def bare.named(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ss: List<&2, Nt.Home>) -> {Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ss, Bd.Book{En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Bd.Known.plain(En.Engine.known(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))}) == Lo.Src.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lo.Src.bare{n, h}, ss) : Wk.Walk<Bd.Book, Ob.Obj>}:
  Equal.trans(Wk.Walk<Bd.Book, Ob.Obj>, Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ss, Bd.Book{En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Bd.Known.plain(En.Engine.known(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))}), Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~(u0 => u1 => Wk.Book.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, u0, u1)), Co.Engine.defs(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ss, Bd.Book{Co.Engine.defs(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Bd.Known.plain(Co.Engine.known(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))}), Lo.Src.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lo.Src.bare{n, h}, ss),
    walk.named(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), ss), bare.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, n, h, ss))

def plain.step(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +q: Ob.Obj, +e: {Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, En.Engine.runtime(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Bd.Known.plain(En.Engine.known(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))) == q : Ob.Obj}) ->
  {Bui.Book.step(En.Engine.runtime(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Bd.Known.plain(En.Engine.known(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))) == Lk.Linked.step(Lk.Linked.empty(), q, La.Walk.edits(Ob.Obj, Bd.Book, Lo.Src.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lo.Src.bare{n, h}, Ob.Obj.homes(q, Nil{})))) : Lk.Step}:
  +rt = En.Engine.runtime(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))
  +dt = En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))
  +kn = Bd.Known.plain(En.Engine.known(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))
  +w = Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, dt, Ob.Obj.homes(Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn), Nil{}), Bd.Book{dt, kn})
  %e : {Bui.Book.step(rt, dt, kn) == Lk.Linked.step(Lk.Linked.empty(), _, La.Walk.edits(Ob.Obj, Bd.Book, Lo.Src.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lo.Src.bare{n, h}, Ob.Obj.homes(_, Nil{})))) : Lk.Step}
  %bare.named(n, h, Ob.Obj.homes(Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn), Nil{})) : {Bui.Book.step(rt, dt, kn) == Lk.Linked.step(Lk.Linked.empty(), Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn), La.Walk.edits(Ob.Obj, Bd.Book, _)) : Lk.Step}
  %Wg.walk.same(dt, Ob.Obj.homes(Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn), Nil{}), Bd.Book{dt, kn}) : {Bui.Book.step(rt, dt, kn) == Lk.Linked.step(Lk.Linked.empty(), Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn), La.Walk.edits(Ob.Obj, Bd.Book, _)) : Lk.Step}
  Equal.trans(Lk.Step, Bui.Book.step(rt, dt, kn), Bui.Walk.step(w, Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn)), Lk.Linked.step(Lk.Linked.empty(), Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn), La.Walk.edits(Ob.Obj, Bd.Book, w)), book.step(rt, dt, kn), step.of(w, Rt(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, kn)))

def Li.the_plain_program(n, h, ds, same):
  +e = {same : Op.Same(Ob.Obj, Lk.Linked, ds, h)}
  +q = La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds)
  (La.Walk.edits(Ob.Obj, Bd.Book, Lo.Src.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lo.Src.bare{n, h}, Ob.Obj.homes(q, Nil{}))),
    (plain.step(n, h, q, start.is(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, n, h, ds, e)),
      (fair(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~En.Link.none, ~Pn.names.found, Lo.Src.bare{n, h}, ds, e, Ob.Obj.homes(q, Nil{})), homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~Fa.names.in, ~Pn.names.found, Lo.Src.bare{n, h}, ds, e, Op.Seed.runtime(Ob.Obj, n), 0n, {==}))))
