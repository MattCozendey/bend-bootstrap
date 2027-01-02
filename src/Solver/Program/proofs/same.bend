import Base
import ../../../Book/impl.bend as Bk
import ../../../Book/Same/impl.bend as Sm
import ../../../Book/Same/proof.bend as Ps
import ../../Core/solver_laws.bend as Sl
import ../same.bend as Same
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/kit.bend as K

# What the comparison takes for the same is the same
# ==================================================

def bool(x: Bool, y: Bool, +h: {Same.Bool.same(x, y) == True{} : Bool}) -> {x == y : Bool}:
  match x:
    case False{}:
      match y:
        case False{}:
          {==}
        case True{}:
          h
    case True{}:
      match y:
        case False{}:
          Equal.sym(Bool, y, x, h)
        case True{}:
          {==}

# defs of one name that the comparison takes for the same are the same
def defn(d: Bk.Def, e: Bk.Def, n: {Sl.Def.name(d) == Sl.Def.name(e) : List<&2, Word(8n)>}, +h: {Same.Def.same(d, e) == True{} : Bool}) -> {d == e : Bk.Def}:
  match d e:
    case Bk.Def{+k, +T, +v, +o} Bk.Def{_, +U, +w, +p}:
      +h1 = {Ps.then.r(Same.Bool.same(o, p), _ => Sm.Bool.then(Sm.Term.same(v, w), _ => Sm.Term.same(T, U)), h) : {Sm.Bool.then(Sm.Term.same(v, w), _ => Sm.Term.same(T, U)) == True{} : Bool}}
      %n : {d == Bk.Def{_, U, w, p} : Bk.Def}
      %bool(o, p, Ps.then.l(Same.Bool.same(o, p), _ => Sm.Bool.then(Sm.Term.same(v, w), _ => Sm.Term.same(T, U)), h)) : {d == Bk.Def{k, U, w, _} : Bk.Def}
      %Ps.term.eq(v, w, Ps.then.l(Sm.Term.same(v, w), _ => Sm.Term.same(T, U), h1)) : {d == Bk.Def{k, U, _, o} : Bk.Def}
      %Ps.term.eq(T, U, Ps.then.r(Sm.Term.same(v, w), _ => Sm.Term.same(T, U), h1)) : {d == Bk.Def{k, _, v, o} : Bk.Def}
      {==}
