# Link: the program of a source
# =============================
#
# The laws speak of the module of a source. They need this of the linker: the module is
# that of a linked program with the functions of the source (Of).

import Base
import ../../../Wasm/impl.bend as Wm
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/module.bend as M
import ../spec.bend as Ls
import ./slots.bend as Sl
import ./fine.bend as Fi
import ./batch.bend as Ba
import ./subset.bend as Su

def Bs() -> Data:
  List<&2, Word(8n)>

# the functions of a source
def Funs(c: Ls.Source) -> List<&2, Nt.Fun>:
  match c:
    case Ls.Source{rs, ss, ps}:
      Nt.Parts.funs(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})

# w is the module of a linked program with the functions of c
def Of(-c: Ls.Source, -w: Bs()) -> Data:
  Sigma<&2, &2, Sl.Linked, l => K.P2(Sl.Good(l, Funs(c)), {w == M.Mod.bytes(Sl.Linked.mod(l)) : Bs()})>

def valid(c: Ls.Source, +ds: List<&2, Nat>, h: {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}) -> Fi.Valid(Funs(c), ds):
  match c:
    case Ls.Source{+rs, +ss, +ps}:
      +qs = {Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps} : List<&2, Nt.Part>}
      +fs = Nt.Parts.funs(qs)
      +b1 = Nt.Parts.are_named(qs)
      +b2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
      +b3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
      +b4 = Nt.Fun.all_valid(fs, fs, ds)
      +h1 = {h : {(b1 && b2 && b3 && b4) == True{} : Bool}}
      +h2 = K.and.l(b1 && b2 && b3, b4, h1)
      +h3 = K.and.l(b1 && b2, b3, h2)
      (K.and.r(b1 && b2 && b3, b4, h1), (K.and.r(b1, b2, h3), K.and.r(b1 && b2, b3, h2)))

# In the subset
# -------------

def session.inside(+c: Ls.Source, +ds: List<&2, Nat>, +w: Bs(), h: {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}, l: Of(c, w), +f: Nat, +i: Bs(), +as: List<&2, Bs()>, +e: Wm.Wasm.Engine) ->
  Su.Inside(Wm.Wasm.run_session(f, w, i, as, e)):
  (+m, p) = l
  (g, q) = p
  %Equal.sym(Bs(), w, M.Mod.bytes(Sl.Linked.mod(m)), q) : Su.Inside(Wm.Wasm.run_session(f, _, i, as, e))
  Su.linked(m, Funs(c), ds, g, valid(c, ds, h), f, i, as, e)

# the law of sessions
def session(+c: Ls.Source, +ds: List<&2, Nat>, +w: Bs(), h: {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}, l: Of(c, w), +f: Nat, +i: Bs(), +as: List<&2, Bs()>, +e: Wm.Wasm.Engine) ->
  {Wm.Wasm.run_session(f, w, i, as, e) != Wm.Wasm.SessionOutcome.unsupported{} : Wm.Wasm.SessionOutcome}:
  Su.inside(Wm.Wasm.run_session(f, w, i, as, e), session.inside(c, ds, w, h, l, f, i, as, e))

# the law of runs
def run(+c: Ls.Source, +ds: List<&2, Nat>, +w: Bs(), h: {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}, l: Of(c, w), +f: Nat, +i: Bs(), +e: Wm.Wasm.Engine) ->
  {Wm.Wasm.run(f, w, i, e) != Wm.Wasm.Outcome.unsupported{} : Wm.Wasm.Outcome}:
  %Equal.sym(Wm.Wasm.Outcome, Wm.Wasm.run(f, w, i, e), Ba.Out(Wm.Wasm.run_session(f, w, i, Nil{}, e)), Ba.run(f, w, i, e)) : {_ != Wm.Wasm.Outcome.unsupported{} : Wm.Wasm.Outcome}
  Su.out.inside(Wm.Wasm.run_session(f, w, i, Nil{}, e), session.inside(c, ds, w, h, l, f, i, Nil{}, e))
