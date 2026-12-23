import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ./par.bend as P
import ./meta_subst.bend as MS

# Reduction under shift and substitution
# ======================================
#
# bend/bend2/bendtt.lean, S2: par_ren, par_sub, par_inst, and so for runs of steps. The book
# is a value (+ds), since the case of δ reads the body of the def to see that it is closed. A
# step is not Data, so the steps between two environments are kept as Step, a copy of Th.Par
# that is Data. The cases of the rules are made by a script from a table of the rules.

# The body of a def
# -----------------

# a term that is u
type Got<-u: Bk.Term> is Data:
  Got{v: Bk.Term, e: {v == u : Bk.Term}}

def Got.body(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Efq{}
    case Some{Bk.Def{_, _, v, _}}:
      v

def Got.none(m: Maybe<Bk.Def>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

# the body of a def that the book has, as a value
def Got.of(-u: Bk.Term, m: Maybe<Bk.Def>, -n: List<&2, Word(8n)>, -T: Bk.Term, -o: Bool, e: {m == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> Got<u>:
  match m:
    case None{}:
      Empty.absurd(Got<u>, (%e : Got.none(_); Unit{} : Empty))
    case Some{+d}:
      Got{Got.body(Some{d}), Equal.cong(Maybe<Bk.Def>, Bk.Term, x => Got.body(x), Some{d}, Some{Bk.Def{n, T, u, o}}, e)}

def Got.shift(-u: Bk.Term, g: Got<u>, +d: Nat, +c: Nat, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}) -> {u == Ev.Term.shift(u, d, c) : Bk.Term}:
  match g:
    case Got{+v, +e}:
      %e : {_ == Ev.Term.shift(_, d, c) : Bk.Term}
      MS.closed_up(v, d, c, (%Equal.sym(Bk.Term, v, u, e) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec))

def Got.subst(-u: Bk.Term, g: Got<u>, +e2: List<&2, Bk.Term>, +d: Nat, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}) -> {u == Ev.Term.subst(u, e2, d) : Bk.Term}:
  match g:
    case Got{+v, +e}:
      %e : {_ == Ev.Term.subst(_, e2, d) : Bk.Term}
      MS.closed_any(v, e2, d, (%Equal.sym(Bk.Term, v, u, e) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec))

# Steps as Data
# -------------
