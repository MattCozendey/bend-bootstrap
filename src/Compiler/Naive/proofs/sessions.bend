# Naive: the laws of sessions
# ===========================
#
# Turn by turn, from the lemmas on one turn (turn.bend) and on its end (request.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../impl.bend as Nv
import ../spec.bend as Sp
import ../turns.bend as Nu
import ./kit.bend as K
import ./lin.bend as Li
import ./size.bend as Si
import ./eval.bend as E
import ./state3.bend as S3
import ./fwd.bend as Fw
import ./turn.bend as Tn
import ./request.bend as Rq
import ./final.bend as Fi

# where Eval's run is after m steps from t, as a step of a session
def At(+ds: List<&2, Bk.Def>, +m: Nat, t: Bk.Term) -> Maybe<&2, Sn.Session.Step>:
  Sn.Session.step_of(ds, El.Eval.steps(m, ds, t))

# a value of Eval is what it is as a step
def at.val(+ds: List<&2, Bk.Def>, -m: Nat, -t: Bk.Term, +u: Bk.Term, e: {El.Eval.steps(m, ds, t) == Some{u} : Maybe<Bk.Term>}, hv: E.Vl(ds, u)) -> {At(ds, m, t) == Sn.Session.unstep(u) : Maybe<&2, Sn.Session.Step>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.steps(m, ds, t), Some{u}, e) : {Sn.Session.step_of(ds, _) == Sn.Session.unstep(u) : Maybe<&2, Sn.Session.Step>}
  %Equal.sym(Bool, El.Eval.vals(ds, u, False{}), True{}, hv) : {Sn.Session.step_of.if(_, u) == Sn.Session.unstep(u) : Maybe<&2, Sn.Session.Step>}
  {==}

# What K says, Eval says
# ----------------------

# Eval's run from t ends a turn as T does, when T is a result or a request
def Snd(+ds: List<&2, Bk.Def>, +t: Bk.Term, T: Nu.Turn) -> Data:
  match T:
    case Nu.Turn.halt{o}:
      Sigma<&2, &2, Nat, m => {At(ds, m, t) == Some{Sn.Session.Step.halt{o}} : Maybe<&2, Sn.Session.Step>}>
    case Nu.Turn.ask{r, k}:
      Sigma<&2, &2, Nat, m => Sigma<&2, &2, Bk.Term, tk => K.P2({At(ds, m, t) == Some{Sn.Session.Step.do{r, tk}} : Maybe<&2, Sn.Session.Step>}, Tn.Of(ds, k, tk))>>
    case _:
      Rq.Tt()

def snd.rel(+ds: List<&2, Bk.Def>, +t: Bk.Term, +m: Nat, T: Nu.Turn, s: Maybe<&2, Sn.Session.Step>, +e: {At(ds, m, t) == s : Maybe<&2, Sn.Session.Step>}, h: Rq.TurnRel(ds, T, s)) -> Snd(ds, t, T):
  match T s:
    case Nu.Turn.halt{o} Some{Sn.Session.Step.halt{p}}:
      (m, (%Equal.sym(List<&2, Word(8n)>, o, p, h) : {At(ds, m, t) == Some{Sn.Session.Step.halt{_}} : Maybe<&2, Sn.Session.Step>}; e : {At(ds, m, t) == Some{Sn.Session.Step.halt{o}} : Maybe<&2, Sn.Session.Step>}))
    case Nu.Turn.ask{r, k} Some{Sn.Session.Step.do{p, +tk}}:
      (hr, ho) = h
      (m, tk, (%Equal.sym(List<&2, Word(8n)>, r, p, hr) : {At(ds, m, t) == Some{Sn.Session.Step.do{_, tk}} : Maybe<&2, Sn.Session.Step>}; e : {At(ds, m, t) == Some{Sn.Session.Step.do{r, tk}} : Maybe<&2, Sn.Session.Step>}), ho)
    case Nu.Turn.none{} None{}:
      {==}
    case Nu.Turn.halt{_} None{}:
      Empty.absurd(Snd(ds, t, T), h)
    case Nu.Turn.halt{_} Some{Sn.Session.Step.do{_, _}}:
      Empty.absurd(Snd(ds, t, T), h)
    case Nu.Turn.ask{_, _} None{}:
      Empty.absurd(Snd(ds, t, T), h)
    case Nu.Turn.ask{_, _} Some{Sn.Session.Step.halt{_}}:
      Empty.absurd(Snd(ds, t, T), h)
    case Nu.Turn.none{} Some{_}:
      {==}
    case Nu.Turn.wrong{} _:
      {==}
    case Nu.Turn.more{} _:
      {==}

def snd.val(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Cd.Val, h: Sigma<&2, &2, Bk.Term, u => K.P2(Tn.Gets(ds, t, u), Tn.Of(ds, v, u))>) -> Snd(ds, t, Nu.Val.turn(v)):
  (+u, (+m, em), +hv) = h
  snd.rel(ds, t, m, Nu.Val.turn(v), Sn.Session.unstep(u), at.val(ds, m, t, u, em, Tn.vl(ds, v, u, hv)), Rq.ends(ds, v, u, hv))

# r: where K is after n steps from s
def snd.at(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Tn.Same(ds, Nil{}, s, t), +n: Nat, r: Cd.Step, e: {Cd.State.run(n, Nv.Book.code(ds), s) == r : Cd.Step}) -> Snd(ds, t, Nu.Step.turn(r)):
  match r:
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.done{+v}:
      snd.val(ds, t, v, Tn.sound(ds, s, t, h, n, v, e))
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

def snd(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Tn.Same(ds, Nil{}, s, t), +n: Nat) -> Snd(ds, t, Nu.Step.turn(Cd.State.run(n, Nv.Book.code(ds), s))):
  snd.at(ds, s, t, h, n, Cd.State.run(n, Nv.Book.code(ds), s), {==})

# Traces
# ------

def tr.is_halt(e: Nt.End) -> Bool:
  match e:
    case Nt.End.halt{_, _}:
      True{}
    case _:
      False{}

def tr.is_yield(e: Nt.End) -> Bool:
  match e:
    case Nt.End.yield{_}:
      True{}
    case _:
      False{}

def tr.is(e: Nt.End) -> Bool:
  match e:
    case Nt.End.halt{_, _}:
      True{}
    case Nt.End.yield{_}:
      True{}
    case _:
      False{}

def tr.of(e: Nt.End) -> Maybe<&2, Sn.Session.Trace>:
  match e:
    case Nt.End.halt{rs, o}:
      Some{Sn.Session.Trace.halt{rs, o}}
    case Nt.End.yield{rs}:
      Some{Sn.Session.Trace.yield{rs}}
    case _:
      None{}

def tr.end(tr: Sn.Session.Trace) -> {tr.of(Nu.Trace.end(tr)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def tr.after(req: List<&2, Word(8n)>, e: Nt.End) -> {tr.of(Nt.End.after(req, e)) == Sn.Session.trace.cons(req, tr.of(e)) : Maybe<&2, Sn.Session.Trace>}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}
