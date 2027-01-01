# Link: the program of a source
# =============================
#
# The laws speak of the module of a source. They need this of the linker: the module is that
# of a linked program with the functions of the source, which uses the labels of their code
# (Of).

import Base
import ../../tuning.bend as Tune
import ../../../shared/outcome.bend as Oc
import ../../Model/impl.bend as Wm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/module.bend as M
import ./slots.bend as Sl
import ./fine.bend as Fi
import ./subset.bend as Su
import ./world_of.bend as Wo
import ../../../../Compiler/Runtime/program.bend as Rup

def Bs() -> Data:
  List<&2, Word(8n)>

# the functions of a source
def Funs(c: Rup.Source) -> List<&2, Nt.Fun>:
  match c:
    case Rup.Source{rs, ss, ps}:
      Nt.Parts.funs(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})

# w is the module of a linked program with the functions of c, and with the labels of their
# code: what the linker guarantees of the module of c
def Of(-c: Rup.Source, -w: Bs()) -> Data:
  Sigma<&2, &2, Sl.Linked, l => K.P2(Sl.Good(l, Funs(c)), K.P2(Wo.Labs(Funs(c), Wo.Nums(l)), {w == M.Mod.bytes(Sl.Linked.mod(l)) : Bs()}))>

def valid(c: Rup.Source, +ds: List<&2, Nat>, h: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}) -> Fi.Valid(Funs(c), ds):
  match c:
    case Rup.Source{+rs, +ss, +ps}:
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

def session.inside(+c: Rup.Source, +ds: List<&2, Nat>, +w: Bs(), h: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, l: Of(c, w), +f: Nat, +i: Bs(), +as: List<&2, Bs()>, +e: Wm.Wasm.Engine) ->
  Su.Inside(Wm.Wasm.run_session(f, w, i, as, e)):
  (+m, p) = l
  (g, q) = p
  (_, e0) = q
  %Equal.sym(Bs(), w, M.Mod.bytes(Sl.Linked.mod(m)), e0) : Su.Inside(Wm.Wasm.run_session(f, _, i, as, e))
  Su.linked(m, Funs(c), ds, g, valid(c, ds, h), f, i, as, e)

# a_session_is_in_the_subset
def session(+c: Rup.Source, +ds: List<&2, Nat>, +w: Bs(), h: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, l: Of(c, w), +f: Nat, +i: Bs(), +as: List<&2, Bs()>, +e: Wm.Wasm.Engine) ->
  {Wm.Wasm.run_session(f, w, i, as, e) != Oc.Outcome.unsupported{} : Oc.Outcome}:
  Su.inside(Wm.Wasm.run_session(f, w, i, as, e), session.inside(c, ds, w, h, l, f, i, as, e))
