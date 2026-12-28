# The runtime alone fits into a module
# ====================================
#
# When a program is too large even without the optimizer, the module only says so. Law 1
# needs that this one fits. The runtime of the compiler is a constant, and Bend must not
# compare two forms of it: it would evaluate all its functions. So each step here is for
# any functions, and the constant comes in at the end.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/object.bend as Oj
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Wasm/Build/proofs/status.bend as Ts
import ../../../Compiler/Wasm/Build/proofs/walk_sound.bend as Ws
import ../../../Compiler/Wasm/proofs/build.bend as Cb
import ../../../Compiler/Wasm/Build/impl.bend as Bui

def Fits(+rt: Ob.Obj, +s: Nt.Wd) -> Data:
  {Lk.Linked.fits(Bui.Status.linked(rt, s)) == True{} : Bool}

# the runtime rs is small, and what starts the program is little
def few.fits(+rs: List<&2, Nt.Fun>, +s: Nt.Wd, h: {Ts.Few(Oj.Funs.put(rs)) == True{} : Bool}, g: {Ts.Little(Ts.Status.rest(s)) == True{} : Bool}) -> Fits(Ob.Obj.of(rs), s):
  %Equal.sym(Lk.Linked, Bui.Status.linked(Ob.Obj.of(rs), s), Nb.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), s), Nil{}), Ts.status.linked(Ob.Obj.of(rs), s)) : {Lk.Linked.fits(_) == True{} : Bool}
  %Ts.status.own(Ob.Obj.of(rs), s) : {Lk.Linked.fits(Nb.Parts.linked(_, Nil{})) == True{} : Bool}
  %Ws.with.made(rs, Ts.Status.start(s)) : {Lk.Linked.fits(Nb.Parts.linked(_, Nil{})) == True{} : Bool}
  Ts.both.fit(Oj.Funs.put(rs), Ts.Status.rest(s), h, g)

def word.is() -> {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}:
  {==}

def runtime.fits() -> Fits(Ob.Obj.of(Rt.Runtime.funs()), Nt.Status.memory()):
  %word.is() : Fits(Ob.Obj.of(Rt.Runtime.funs()), _)
  few.fits(Rt.Runtime.funs(), Ss.Status.word(False{}), Ts.runtime.few(), Ts.rest.little(False{}))

def own.runtime(+o: Bd.Own) -> {Ob.Obj.of(Bd.Own.funs(o)) == Bui.Own.runtime(o) : Ob.Obj}:
  {==}

# FACT: the program that only says that the memory is full fits into a module
def room(o: Bd.Own) -> Fits(Bui.Own.runtime(o), Nt.Status.memory()):
  match o:
    case Bd.Own{}:
      %own.runtime(Bd.Own{}) : Fits(_, Nt.Status.memory())
      %Cb.own.is() : Fits(Ob.Obj.of(_), Nt.Status.memory())
      runtime.fits()
