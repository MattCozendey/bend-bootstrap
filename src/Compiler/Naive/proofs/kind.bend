# Naive: which defs are functions
# ================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../impl.bend as Nv
import ./kit.bend as K
import ./walk.bend as W
import ./arity.bend as Ar

def waits.ev(w: W.WR) -> {El.Eval.waits(W.ev(w)) == Ar.is_wait(w) : Bool}:
  match w:
    case W.WR.leaf{_, _, _}: {==}
    case W.WR.waits{_, _}: {==}
    case W.WR.none{}: {==}

# a def of the body v is a function when its walk waits
def fun.eq(v: Bk.Term) -> {Nv.Term.is_fun(v) == Ar.is_wait(W.WP(v, Nil{}, Nil{})) : Bool}:
  Vt.term.at.f(8n, Bool, v, t => Nv.Term.is_fun(t), t => Ar.is_wait(W.WP(t, Nil{}, Nil{})), t => b => {b == Ar.is_wait(W.WP(t, Nil{}, Nil{})) : Bool},
    _ => {==}, {==},
    +q => +f => +x =>
      Vt.term.at.f(0n, Bool, x, x0 => Nv.Term.is_fun(Bk.Term.App{q, f, x0}), x0 => Ar.is_wait(W.WP(Bk.Term.App{q, f, x0}, Nil{}, Nil{})), x0 => b => {b == Ar.is_wait(W.WP(Bk.Term.App{q, f, x0}, Nil{}, Nil{})) : Bool},
        _ => {==}, {==},
        +i =>
          +t = {Bk.Term.App{q, f, Bk.Term.Var{i}} : Bk.Term}
          Equal.trans(Bool, El.Eval.waits(El.Eval.walk(t, Nil{}, Nil{})), El.Eval.waits(W.ev(W.WP(t, Nil{}, Nil{}))), Ar.is_wait(W.WP(t, Nil{}, Nil{})),
            Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, m => El.Eval.waits(m), El.Eval.walk(t, Nil{}, Nil{}), W.ev(W.WP(t, Nil{}, Nil{})), W.wp.eval(t, Nil{}, Nil{})), waits.ev(W.WP(t, Nil{}, Nil{})))))

# the walk of a function waits
def fun.waits(+v: Bk.Term, h: {Nv.Term.is_fun(v) == True{} : Bool}) -> {Ar.is_wait(W.WP(v, Nil{}, Nil{})) == True{} : Bool}:
  %fun.eq(v) : {_ == True{} : Bool}
  h

def run.waits(+v: Bk.Term, h: {Nv.Term.is_fun(v) == False{} : Bool}) -> {Ar.is_wait(W.WP(v, Nil{}, Nil{})) == False{} : Bool}:
  %fun.eq(v) : {_ == False{} : Bool}
  h

def wr.wait(w: W.WR, h: {Ar.is_wait(w) == True{} : Bool}) -> Sigma<&2, &2, Bk.Term, u => Sigma<&2, &2, List<&2, Bk.Term>, e => {w == W.WR.waits{u, e} : W.WR}>>:
  match w:
    case W.WR.waits{+u, +e}: (u, e, {==})
    case W.WR.leaf{+u, +e, +xs}: K.ff(Sigma<&2, &2, Bk.Term, u2 => Sigma<&2, &2, List<&2, Bk.Term>, e2 => {W.WR.leaf{u, e, xs} == W.WR.waits{u2, e2} : W.WR}>>, h)
    case W.WR.none{}: K.ff(Sigma<&2, &2, Bk.Term, u2 => Sigma<&2, &2, List<&2, Bk.Term>, e2 => {W.WR.none{} == W.WR.waits{u2, e2} : W.WR}>>, h)
