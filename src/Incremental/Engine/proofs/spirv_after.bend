# The SPIR-V engine after a compile
# =================================
#
# What group_work.bend says of a compile, in the words of the SPIR-V engine.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Targets/Spirv/tuning.bend as Tune
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../spirv.bend as Es
import ../core.bend as Co
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./law_steps.bend as Ls
import ./group_work.bend as Gw
import ./facts_spirv.bend as Fs

def Seed() -> Data:
  Op.Seed<Ed.Runtime>

def Ops() -> Data:
  Op.Ops(Es.Obj(), Ed.Linked)

def Turns() -> Data:
  Tn.Turns(Ed.Runtime, Es.Obj())

def run(+h: Ops(), +n: Seed()) -> Es.Engine():
  Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)

def Kept(+n: Seed(), +h: Ops(), +ts: Turns()) -> Data:
  La.Kept(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, h, ts)

def try(+st: Es.Engine()) -> Co.Compiled<Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch>:
  Co.Engine.try(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.with, ~Ed.Runtime.homes, ~Es.Link.none, ~Es.Link.step, st)

def After(+st1: Es.Engine(), +n: Seed(), +h: Ops(), +ds: List<&2, Bk.Def>) -> Data:
  Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, st1, n, h, ds)

def Compiled.engine(c: Es.Compiled()) -> Es.Engine():
  match c:
    case Co.Compiled{_, st, _}:
      st

# the end of a compile
def end(c: Co.Compiled<Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch>) -> Es.Compiled():
  Co.Compiled.end(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Compiled(), ~Es.Link.none, ~Ed.Plain.patches, ~(ps => s => ok => Co.Compiled{ps, s, ok}), c)

def final(c: Co.Compiled<Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch>) -> Es.Engine():
  Gw.Tried.final(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~Es.Link.none, c)

def final.is(c: Co.Compiled<Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch>) -> {final(c) == Compiled.engine(end(c)) : Es.Engine()}:
  match c:
    case Co.Compiled{_, _, True{}}:
      {==}
    case Co.Compiled{_, _, False{}}:
      {==}

def compile.is(+st: Es.Engine()) -> {end(try(st)) == Es.Engine.compile(st) : Es.Compiled()}:
  {==}

# FACT: a compile asks for objects, and ends with those of the whole program
def compile.after(+n: Seed(), +h: Ops(), +ds: List<&2, Bk.Def>, +ts: Turns(), +same: Op.Same(Es.Obj(), Ed.Linked, ds, h), kept: Kept(n, h, ts)) -> After(Compiled.engine(Es.Engine.compile(run(h, n))), n, h, ds):
  %compile.is(run(h, n)) : After(Compiled.engine(_), n, h, ds)
  %final.is(try(run(h, n))) : After(_, n, h, ds)
  Gw.try.after(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step,
    ~Fs.names.in, ~Fs.obj.defs, ~Fs.names.found, ~Fs.none.start, n, h, ds, ts, same, kept)

# the engine st has had some operations and turns, and its book is ds
def Goes(+st: Es.Engine(), +n: Seed(), +ds: List<&2, Bk.Def>) -> Data:
  Gw.Goes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, st, n, ds)

# FACT: a compile keeps it so
def compile.goes(+n: Seed(), +h: Ops(), +ts: Turns(), kept: Kept(n, h, ts)) -> Goes(Compiled.engine(Es.Engine.compile(run(h, n))), n, Op.book(Es.Obj(), Ed.Linked, h)):
  +b = Op.book(Es.Obj(), Ed.Linked, h)
  %compile.is(run(h, n)) : Goes(Compiled.engine(_), n, b)
  %final.is(try(run(h, n))) : Goes(_, n, b)
  Gw.try.goes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step,
    ~Fs.names.in, ~Fs.obj.defs, ~Fs.names.found, ~Fs.none.start, n, h, b, ts, Ls.same.refl(b), kept)
