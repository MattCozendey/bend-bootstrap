# roles: Answer.law of steps.bend
# ===============================
#
# What a helper gives for an offer of the run, its call gives in the source program (helper_answer.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as T
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Spirv/tuning.bend as Tuns
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./cut_ok.bend as Ck
import ./helper_answer.bend as Ha
import ./never.bend as Nv
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./steps.bend as St

# the two facts of the program at the end of Run.good
def Fine(+q: Fs.Prog) -> Data:
  K.P2({Fs.Prog.is_ok(q) == True{} : Bool}, {Ck.Apart(q) == True{} : Bool})

def good.fine(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, h: St.Run.good(~limits, Ro.Run{q, p, i, rs})) -> Fine(q):
  (_, (_, (_, (_, (_, (_, z)))))) = h
  z

def answer.with(~limits: Cfg.Limits, +q: Fs.Prog, z: Fine(q), +path: Pa.Path, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +k: Nat, +t: Pa.Offer,
  +a: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(q, g, t), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~limits, q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> Ha.Answer(k, Fs.Prog.blocks(q), t, v):
  (+ok, +ap) = z
  Ha.answer(~limits, q, ok, ap, path, i, rs, k, t, a, g, cut, m, v, h)

def answer.law(~limits: Cfg.Limits) -> St.Answer.law(~limits):
  +q => +p => +i => +rs => +good => +path => +k => +t => a => +g => cut => +m => +v => h =>
    answer.with(~limits, q, good.fine(~limits, q, p, i, rs, good), path, i, rs, k, t, a, g, cut, m, v, h)

# with the limits of each target, so that the solver sees it
def wasm() -> St.Answer.law(~Tune.limits()):
  answer.law(~Tune.limits())

def spirv() -> St.Answer.law(~Tuns.limits()):
  answer.law(~Tuns.limits())
