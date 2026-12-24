import Base
import ../../../Shared/shared.bend as Sd
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as T
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../values.bend as V
import ../check.bend as Ck
import ./subst.bend as Sp

# Label numbers against names
# ===========================
#
# What a rule of ../check.bend does to a list of label numbers, the theory does to their
# names, when two numbers that differ have names that differ (V.Names.Apart).

def erase_back.if(c: Bool, +ns: Sh.Names, +j: T.Label, +k: T.Label, -rest: List<&2, T.Label>, -er: List<&2, T.Label>, -en: List<&2, List<&2, Word(8n)>>, hc: {T.Label.is_eq(j, k) == c : Bool}, ap: {T.Label.is_eq(j, k) == False{} : Bool} -> {Sd.Name.is_eq(Mn.Label.back(ns, j), Mn.Label.back(ns, k)) == False{} : Bool}, rec: {Mn.Labels.back(ns, er) == en : List<&2, List<&2, Word(8n)>>}) -> {Mn.Labels.back(ns, Ck.Labels.erase.if(c, j, rest, u => er)) == Th.Names.erase.if(Sd.Name.is_eq(Mn.Label.back(ns, j), Mn.Label.back(ns, k)), Mn.Label.back(ns, j), Mn.Labels.back(ns, rest), en) : List<&2, List<&2, Word(8n)>>}:
  match c:
    case True{}:
      %Equal.sym(T.Label, j, k, Sp.label_same(j, k, hc)) : {Mn.Labels.back(ns, rest) == Th.Names.erase.if(Sd.Name.is_eq(Mn.Label.back(ns, _), Mn.Label.back(ns, k)), Mn.Label.back(ns, j), Mn.Labels.back(ns, rest), en) : List<&2, List<&2, Word(8n)>>}
      %Equal.sym(Bool, Sd.Name.is_eq(Mn.Label.back(ns, k), Mn.Label.back(ns, k)), True{}, Pk.name.refl(Mn.Label.back(ns, k))) : {Mn.Labels.back(ns, rest) == Th.Names.erase.if(_, Mn.Label.back(ns, j), Mn.Labels.back(ns, rest), en) : List<&2, List<&2, Word(8n)>>}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(Mn.Label.back(ns, j), Mn.Label.back(ns, k)), False{}, ap(hc)) : {Con{Mn.Label.back(ns, j), Mn.Labels.back(ns, er)} == Th.Names.erase.if(_, Mn.Label.back(ns, j), Mn.Labels.back(ns, rest), en) : List<&2, List<&2, Word(8n)>>}
      %rec : {Con{Mn.Label.back(ns, j), Mn.Labels.back(ns, er)} == Con{Mn.Label.back(ns, j), _} : List<&2, List<&2, Word(8n)>>}
      {==}

# Ck.Labels.erase on numbers is Th.Names.erase on their names: the enum that the rest of a
# label match is checked at (Ck.Job.mat) is the enum of Th.Typed.mat
def erase_back(~ns: Sh.Names, ~ap: V.Names.Apart(ns), ks: List<&2, T.Label>, +k: T.Label) -> {Mn.Labels.back(ns, Ck.Labels.erase(ks, k)) == Th.Names.erase(Mn.Labels.back(ns, ks), Mn.Label.back(ns, k)) : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      erase_back.if(T.Label.is_eq(j, k), ns, j, k, rest, Ck.Labels.erase(rest, k), Th.Names.erase(Mn.Labels.back(ns, rest), Mn.Label.back(ns, k)), {==}, ap(j, k), erase_back(ns, ap, rest, k))
