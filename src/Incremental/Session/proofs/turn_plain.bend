# The engine: programs from a book that does not change
# =====================================================
#
# From what holds of the walk of an engine (La.the_walked_program), by turn_lock.bend: a fresh
# compile has each home once, and so has the program of an engine without the optimizer, which
# is the one that a fresh compile makes.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/proofs/num_reg.bend as G
import ../../../Compiler/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as En
import ./ops.bend as Op
import ./laws.bend as La
import ./turn_lock.bend as Lo

def fair.of(-w: Bd.Walk<En.Engine>, -n: Op.Seed, -h: Op.Ops(), -ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, h, ds, ss)>) -> E.Fair(La.Walk.edits(En.Engine, w), Nil{}):
  (_, r1) = q
  (_, r2) = r1
  (r, _) = r2
  r

def program.of(-w: Bd.Walk<En.Engine>, -n: Op.Seed, -h: Op.Ops(), -ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(w, as, n, h, ds, ss)>) ->
  La.Program(G.Reg.edits(La.Walk.edits(En.Engine, w), Nil{}), La.Walk.table(En.Engine, w), ss, Op.Seed.fuel(n), ds):
  (_, r1) = q
  (_, r2) = r1
  (_, r3) = r2
  (r, _) = r3
  r

def walked(+s: Lo.Src, +ds: List<&2, Bk.Def>, +f: Lo.Fits(s, ds), +ss: List<&2, Nt.Home>) -> Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(Lo.Src.engine(s, ss), as, Lo.Src.seed(s), Lo.Src.ops(s), ds, ss)>:
  La.the_walked_program(Lo.Src.seed(s), Lo.Src.ops(s), ds, Lo.fits.same(s, ds, f), ss)

# FACT: the program of the book of s has each home once
def fair(+s: Lo.Src, +ds: List<&2, Bk.Def>, +f: Lo.Fits(s, ds), +ss: List<&2, Nt.Home>) -> E.Fair(La.Walk.edits(Bd.Book, Lo.Src.walk(s, ss)), Nil{}):
  %Lo.edits.same(s, ds, f, ss) : E.Fair(_, Nil{})
  fair.of(Lo.Src.engine(s, ss), Lo.Src.seed(s), Lo.Src.ops(s), ds, ss, walked(s, ds, f, ss))

# FACT: it is the one of a fresh compile, when it starts with the same homes
def homes(+s: Lo.Src, +ds: List<&2, Bk.Def>, +f: Lo.Fits(s, ds), +rt: Ob.Obj) ->
  {G.Reg.edits(La.Walk.edits(Bd.Book, Lo.Src.walk(s, Ob.Obj.homes(La.Start(rt, Op.Seed.fuel(Lo.Src.seed(s)), ds), Nil{}))), Nil{}) == La.Fresh.homes(rt, Op.Seed.fuel(Lo.Src.seed(s)), ds) : G.Reg()}:
  +u = Op.Seed.fuel(Lo.Src.seed(s))
  +ss = Ob.Obj.homes(La.Start(rt, u, ds), Nil{})
  +w = Lo.Src.engine(s, ss)
  %Lo.edits.same(s, ds, f, ss) : {G.Reg.edits(_, Nil{}) == La.Fresh.homes(rt, u, ds) : G.Reg()}
  La.one_program(u, ds, ss, G.Reg.edits(La.Walk.edits(En.Engine, w), Nil{}), La.Walk.table(En.Engine, w), La.Fresh.homes(rt, u, ds), La.Walk.table(Bd.Book, La.Fresh.walk(rt, u, ds)),
    program.of(w, Lo.Src.seed(s), Lo.Src.ops(s), ds, ss, walked(s, ds, f, ss)), La.the_fresh_program(rt, u, ds))

def La.a_fresh_program_is_new(rt, f, ds):
  fair(Lo.Src.fresh{f, rt, ds}, ds, {==}, Ob.Obj.homes(La.Start(rt, f, ds), Nil{}))

# Without the optimizer
# ---------------------

def step.of(w: Bd.Walk<Bd.Book>, -rt: Ob.Obj) -> {Bd.Walk.step(w, rt) == Lk.Linked.step(Lk.Linked.empty(), rt, La.Walk.edits(Bd.Book, w)) : Lk.Step}:
  match w:
    case Bd.Walk{_, _, _, _, _}:
      {==}

# the runtime of the engine st with its start, without the optimizer
def Rt(+st: En.Engine) -> Ob.Obj:
  Lk.Runtime.with(En.Engine.runtime(st), Bd.Start.funs(Bd.Known.plain(En.Engine.known(st))))

def La.the_plain_program(n, h, ds, same):
  +s = {Lo.Src.bare{n, h} : Lo.Src}
  +st = Op.run(h, n)
  +r = Rt(st)
  +q = La.Start(Op.Seed.runtime(n), 0n, ds)
  +w = Lo.Src.walk(s, Ob.Obj.homes(r, Nil{}))
  +e = {La.the_plain_start(n, h, ds, same) : {r == q : Ob.Obj}}
  +es = La.Walk.edits(Bd.Book, w)
  (es, (Equal.trans(Lk.Step, Bd.Walk.step(w, r), Lk.Linked.step(Lk.Linked.empty(), r, es), Lk.Linked.step(Lk.Linked.empty(), q, es), step.of(w, r), Equal.cong(Ob.Obj, Lk.Step, x => Lk.Linked.step(Lk.Linked.empty(), x, es), r, q, e)),
    (fair(s, ds, same, Ob.Obj.homes(r, Nil{})),
      (%Equal.sym(Ob.Obj, r, q, e) : {G.Reg.edits(La.Walk.edits(Bd.Book, Lo.Src.walk(s, Ob.Obj.homes(_, Nil{}))), Nil{}) == La.Fresh.homes(Op.Seed.runtime(n), 0n, ds) : G.Reg()}; homes(s, ds, same, Op.Seed.runtime(n))))))
