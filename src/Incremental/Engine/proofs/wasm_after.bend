# The WASM engine after a compile
# ===============================
#
# What group_work.bend says of a compile, in the words of the WASM engine.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../impl.bend as En
import ../core.bend as Co
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./group_work.bend as Gw
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ./facts.bend as Fa
import ./prog_names.bend as Pn

def Compiled.engine(c: En.Compiled) -> En.Engine:
  match c:
    case En.Compiled{_, st, _}:
      st

def final.is(c: La.Tried(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch)) -> {Gw.Tried.final(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~En.Link.none, c) == Compiled.engine(En.Compiled.end(c)) : En.Engine}:
  match c:
    case Co.Compiled{_, _, True{}}:
      {==}
    case Co.Compiled{_, _, False{}}:
      {==}

# FACT: a compile asks for objects, and ends with those of the whole program
def compile.after(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(Ob.Obj, Ob.Obj), +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, ts)) -> Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, Compiled.engine(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), n, h, ds):
  %final.is(En.Engine.try(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))) : Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, _, n, h, ds)
  Gw.try.after(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, ~Fa.names.in, ~Fa.obj.defs, ~Pn.names.found, ~Fa.none.start, n, h, ds, ts, same, kept)
