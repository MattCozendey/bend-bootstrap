# Naive: which defs are functions
# ================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Nv
import ./walk.bend as W
import ./arity.bend as Ar
import ../../../Shared/proofs/kit.bend as Ki

def waits.ev(w: W.WR) -> {El.Eval.waits(W.ev(w)) == Ar.is_wait(w) : Bool}:
  match w:
    case W.WR.leaf{_, _, _}:
      {==}
    case W.WR.waits{_, _}:
      {==}
    case W.WR.none{}:
      {==}

# a def of the body v is a function when its walk waits
def fun.eq(v: Bk.Term) -> {Nv.Term.is_fun(v) == Ar.is_wait(W.WP(v, Nil{}, Nil{})) : Bool}:
  match v:
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i}}:
      +t = {v : Bk.Term}
      -t1 = El.Eval.waits(El.Eval.walk(t, Nil{}, Nil{}))
      %waits.ev(W.WP(t, Nil{}, Nil{})) : {t1 == _ : Bool}
      %W.wp.eval(t, Nil{}, Nil{}) : {t1 == El.Eval.waits(_) : Bool}
      {==}
    case Bk.Term.App{_, _, Bk.Term.Ref{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Ann{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Let{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Typ{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Min{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.All{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Lam{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.App{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Sig{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Tup{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Prj{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Enu{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Lab{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Mat{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Efq{}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Eql{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Rfl{}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Rwt{_, _, _}}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# the walk of a function waits
def fun.waits(+v: Bk.Term, h: Ki.Yes(Nv.Term.is_fun(v))) -> Ki.Yes(Ar.is_wait(W.WP(v, Nil{}, Nil{}))):
  %fun.eq(v) : Ki.Yes(_)
  h

def run.waits(+v: Bk.Term, h: Ki.No(Nv.Term.is_fun(v))) -> Ki.No(Ar.is_wait(W.WP(v, Nil{}, Nil{}))):
  %fun.eq(v) : Ki.No(_)
  h

def wr.wait(w: W.WR, h: Ki.Yes(Ar.is_wait(w))) -> Sigma<&2, &2, Bk.Term, u => Sigma<&2, &2, List<&2, Bk.Term>, e => {w == W.WR.waits{u, e} : W.WR}>>:
  match w:
    case W.WR.waits{+u, +e}:
      (u, e, {==})
    case W.WR.leaf{+u, +e, +xs}:
      Ki.ff(Sigma<&2, &2, Bk.Term, u2 => Sigma<&2, &2, List<&2, Bk.Term>, e2 => {w == W.WR.waits{u2, e2} : W.WR}>>, h)
    case W.WR.none{}:
      Ki.ff(Sigma<&2, &2, Bk.Term, u2 => Sigma<&2, &2, List<&2, Bk.Term>, e2 => {w == W.WR.waits{u2, e2} : W.WR}>>, h)
