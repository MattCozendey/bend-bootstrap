# selection: the turns of a joined program
# ========================================
#
# A turn of a joined program ends as the turn of p, in no more words (join_spec.bend). So all
# turns of a run do. Each turn has its own number of steps: a run that ended stays so with more
# steps, so the sum of these numbers serves all turns.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Recode/proofs/turn.bend as Rt
import ../../Recode/proofs/twin.bend as Rj
import ../impl.bend as Sl
import ./better.bend as Be
import ./join_ok.bend as Jo
import ./join_spec.bend as J
import ./join_turn.bend as Jt
import ./run_flow.bend as Rf
import ./spec.bend as Ss

def F(-b: Bool) -> Data:
  {b == False{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def In() -> Data:
  List<&2, Word(8n)>

def Rs() -> Data:
  List<&2, In()>

def Fun() -> Data:
  Maybe<&2, Fl.Val>

# More steps
# ----------

# a run that ended holds no more words
def words.stays(n: Nat, +k: Nat, +bs: Bls(), t: Fl.Step, +h: F(Rf.is_next(Fl.State.run(n, bs, t)))) -> {Fs.Run.words(Nat.add(n, k), bs, t) == Fs.Run.words(n, bs, t) : Nat}:
  match n k t:
    case 0n _ Fl.Step.next{+s}:
      K.ft({Fs.Run.words(k, bs, Fl.Step.next{s}) == 0n : Nat}, h)
    case 0n 0n Fl.Step.done{_}:
      {==}
    case 0n 1n+_ Fl.Step.done{_}:
      {==}
    case 0n 0n Fl.Step.stuck{}:
      {==}
    case 0n 1n+_ Fl.Step.stuck{}:
      {==}
    case 0n 0n Fl.Step.wrong{}:
      {==}
    case 0n 1n+_ Fl.Step.wrong{}:
      {==}
    case 1n+(+m) +k0 Fl.Step.next{+s}:
      Equal.cong(Nat, Nat, x => Nat.max(Fs.State.words(s), x), Fs.Run.words(Nat.add(m, k0), bs, Fl.State.step(bs, s)), Fs.Run.words(m, bs, Fl.State.step(bs, s)), words.stays(m, k0, bs, Fl.State.step(bs, s), h))
    case 1n+_ _ Fl.Step.done{_}:
      {==}
    case 1n+_ _ Fl.Step.stuck{}:
      {==}
    case 1n+_ _ Fl.Step.wrong{}:
      {==}

def turn.words(+n: Nat, +j: Nat, +bs: Bls(), +k: Fun(), +i: In(), h: F(Rf.is_next(J.Goes(n, bs, k, i)))) -> {Fs.Turn.words(Nat.add(n, j), bs, k, i) == Fs.Turn.words(n, bs, k, i) : Nat}:
  words.stays(n, j, bs, Fl.Step.next{Fs.Turn.start(k, i)}, h)

def turn.goes(+n: Nat, +j: Nat, +bs: Bls(), +k: Fun(), +i: In(), h: F(Rf.is_next(J.Goes(n, bs, k, i)))) -> {J.Goes(Nat.add(n, j), bs, k, i) == J.Goes(n, bs, k, i) : Fl.Step}:
  Rf.run.stays(n, j, bs, Fl.Step.next{Fs.Turn.start(k, i)}, h)

# the same for the words of the turns after one that ended with t
def turns.words(rs: Rs(), t: Fs.Turn, +n: Nat, +j: Nat, +bs: Bls(), +h: F(Rf.End.is_more(Fs.Flow.turns(rs, t, n, bs)))) -> {Fs.Flow.turns.words(rs, t, Nat.add(n, j), bs) == Fs.Flow.turns.words(rs, t, n, bs) : Nat}:
  match rs t:
    case Nil{} Fs.Turn.halt{_}:
      {==}
    case Nil{} Fs.Turn.ask{_, _}:
      {==}
    case Nil{} Fs.Turn.none{}:
      {==}
    case Nil{} Fs.Turn.wrong{}:
      {==}
    case Nil{} Fs.Turn.more{}:
      {==}
    case Con{_, _} Fs.Turn.halt{_}:
      {==}
    case Con{_, _} Fs.Turn.none{}:
      {==}
    case Con{_, _} Fs.Turn.wrong{}:
      {==}
    case Con{_, _} Fs.Turn.more{}:
      {==}
    case Con{+r, +rest} Fs.Turn.ask{+q, +f}:
      +t2 = Fs.Flow.turn(n, bs, Some{f}, r)
      +h2 = {Rf.after.more(q, Fs.Flow.turns(rest, t2, n, bs), h) : F(Rf.End.is_more(Fs.Flow.turns(rest, t2, n, bs)))}
      +m2 = {Rf.turns.more(rest, t2, n, bs, h2) : F(Rf.Turn.is_more(t2))}
      %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, j), bs, Some{f}, r), t2, Rf.turn.stays(n, j, bs, Some{f}, r, m2)) :
        {Nat.max(Fs.Turn.words(Nat.add(n, j), bs, Some{f}, r), Fs.Flow.turns.words(rest, _, Nat.add(n, j), bs)) == Nat.max(Fs.Turn.words(n, bs, Some{f}, r), Fs.Flow.turns.words(rest, t2, n, bs)) : Nat}
      %Equal.sym(Nat, Fs.Turn.words(Nat.add(n, j), bs, Some{f}, r), Fs.Turn.words(n, bs, Some{f}, r), turn.words(n, j, bs, Some{f}, r, Rf.step.next(J.Goes(n, bs, Some{f}, r), m2))) :
        {Nat.max(_, Fs.Flow.turns.words(rest, t2, Nat.add(n, j), bs)) == Nat.max(Fs.Turn.words(n, bs, Some{f}, r), Fs.Flow.turns.words(rest, t2, n, bs)) : Nat}
      Equal.cong(Nat, Nat, x => Nat.max(Fs.Turn.words(n, bs, Some{f}, r), x), Fs.Flow.turns.words(rest, t2, Nat.add(n, j), bs), Fs.Flow.turns.words(rest, t2, n, bs), turns.words(rest, t2, n, j, bs, h2))

# One turn
# --------

# a turn of A, with the blocks A, goes wrong; or it ends with s in the blocks A, and in B in at
# most w words
def One(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +s: Fl.Step, +w: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, m => {J.Goes(m, A, k, i) == Fl.Step.wrong{} : Fl.Step}>,
    Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, b => K.P2({J.Goes(a, A, k, i) == s : Fl.Step}, K.P2({J.Goes(b, B, k, i) == s : Fl.Step}, Jo.Le(Fs.Turn.words(b, B, k, i), w)))>>>

# ends that are the same are equal, but for runs that go on
def ends.eq(s: Fl.Step, t: Fl.Step, e: J.Ends(s, t), h: F(Rf.is_next(s))) -> {s == t : Fl.Step}:
  match s t:
    case Fl.Step.next{+x} Fl.Step.next{+y}:
      K.ft({Fl.Step.next{x} == Fl.Step.next{y} : Fl.Step}, h)
    case Fl.Step.next{+x} Fl.Step.done{+y}:
      K.ft({Fl.Step.next{x} == Fl.Step.done{y} : Fl.Step}, h)
    case Fl.Step.next{+x} Fl.Step.stuck{}:
      K.ft({Fl.Step.next{x} == Fl.Step.stuck{} : Fl.Step}, h)
    case Fl.Step.next{+x} Fl.Step.wrong{}:
      K.ft({Fl.Step.next{x} == Fl.Step.wrong{} : Fl.Step}, h)
    case Fl.Step.done{+x} Fl.Step.next{+y}:
      Empty.absurd({Fl.Step.done{x} == Fl.Step.next{y} : Fl.Step}, e)
    case Fl.Step.done{+x} Fl.Step.done{+y}:
      Equal.cong(Fl.Val, Fl.Step, z => Fl.Step.done{z}, x, y, e)
    case Fl.Step.done{+x} Fl.Step.stuck{}:
      Empty.absurd({Fl.Step.done{x} == Fl.Step.stuck{} : Fl.Step}, e)
    case Fl.Step.done{+x} Fl.Step.wrong{}:
      Empty.absurd({Fl.Step.done{x} == Fl.Step.wrong{} : Fl.Step}, e)
    case Fl.Step.stuck{} Fl.Step.next{+y}:
      Empty.absurd({Fl.Step.stuck{} == Fl.Step.next{y} : Fl.Step}, e)
    case Fl.Step.stuck{} Fl.Step.done{+y}:
      Empty.absurd({Fl.Step.stuck{} == Fl.Step.done{y} : Fl.Step}, e)
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      {==}
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      Empty.absurd({Fl.Step.stuck{} == Fl.Step.wrong{} : Fl.Step}, e)
    case Fl.Step.wrong{} Fl.Step.next{+y}:
      Empty.absurd({Fl.Step.wrong{} == Fl.Step.next{y} : Fl.Step}, e)
    case Fl.Step.wrong{} Fl.Step.done{+y}:
      Empty.absurd({Fl.Step.wrong{} == Fl.Step.done{y} : Fl.Step}, e)
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      Empty.absurd({Fl.Step.wrong{} == Fl.Step.stuck{} : Fl.Step}, e)
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      {==}

def ends.sym(s: Fl.Step, t: Fl.Step, e: J.Ends(s, t)) -> J.Ends(t, s):
  match s t:
    case Fl.Step.next{+x} Fl.Step.next{+y}:
      Unit{}
    case Fl.Step.next{+x} Fl.Step.done{+y}:
      Empty.absurd(J.Ends(Fl.Step.done{y}, Fl.Step.next{x}), e)
    case Fl.Step.next{+x} Fl.Step.stuck{}:
      Empty.absurd(J.Ends(Fl.Step.stuck{}, Fl.Step.next{x}), e)
    case Fl.Step.next{+x} Fl.Step.wrong{}:
      Empty.absurd(J.Ends(Fl.Step.wrong{}, Fl.Step.next{x}), e)
    case Fl.Step.done{+x} Fl.Step.next{+y}:
      Empty.absurd(J.Ends(Fl.Step.next{y}, Fl.Step.done{x}), e)
    case Fl.Step.done{+x} Fl.Step.done{+y}:
      Equal.sym(Fl.Val, x, y, e)
    case Fl.Step.done{+x} Fl.Step.stuck{}:
      Empty.absurd(J.Ends(Fl.Step.stuck{}, Fl.Step.done{x}), e)
    case Fl.Step.done{+x} Fl.Step.wrong{}:
      Empty.absurd(J.Ends(Fl.Step.wrong{}, Fl.Step.done{x}), e)
    case Fl.Step.stuck{} Fl.Step.next{+y}:
      Empty.absurd(J.Ends(Fl.Step.next{y}, Fl.Step.stuck{}), e)
    case Fl.Step.stuck{} Fl.Step.done{+y}:
      Empty.absurd(J.Ends(Fl.Step.done{y}, Fl.Step.stuck{}), e)
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      Empty.absurd(J.Ends(Fl.Step.wrong{}, Fl.Step.stuck{}), e)
    case Fl.Step.wrong{} Fl.Step.next{+y}:
      Empty.absurd(J.Ends(Fl.Step.next{y}, Fl.Step.wrong{}), e)
    case Fl.Step.wrong{} Fl.Step.done{+y}:
      Empty.absurd(J.Ends(Fl.Step.done{y}, Fl.Step.wrong{}), e)
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      Empty.absurd(J.Ends(Fl.Step.stuck{}, Fl.Step.wrong{}), e)
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      Unit{}

def fwd.go(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +n: Nat, +a: Nat, +b: Nat, +h: F(Rf.is_next(J.Goes(n, A, k, i))), e: J.Ends(J.Goes(Nat.add(n, a), A, k, i), J.Goes(Nat.add(n, b), B, k, i)),
  l: Jo.Le(Fs.Turn.words(Nat.add(n, b), B, k, i), Fs.Turn.words(Nat.add(n, a), A, k, i))) -> One(A, B, k, i, J.Goes(n, A, k, i), Fs.Turn.words(n, A, k, i)):
  Inr{(n, (Nat.add(n, b), ({==}, (Equal.sym(Fl.Step, J.Goes(n, A, k, i), J.Goes(Nat.add(n, b), B, k, i), ends.eq(J.Goes(n, A, k, i), J.Goes(Nat.add(n, b), B, k, i), (%turn.goes(n, a, A, k, i, h) : J.Ends(_, J.Goes(Nat.add(n, b), B, k, i)); e), h)),
    (%turn.words(n, a, A, k, i, h) : Jo.Le(Fs.Turn.words(Nat.add(n, b), B, k, i), _); l)))))}

def bwd.go(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +n: Nat, +a: Nat, +b: Nat, +h: F(Rf.is_next(J.Goes(n, B, k, i))), e: J.Ends(J.Goes(Nat.add(n, a), A, k, i), J.Goes(Nat.add(n, b), B, k, i))) ->
  One(A, B, k, i, J.Goes(n, B, k, i), Fs.Turn.words(n, B, k, i)):
  Inr{(Nat.add(n, a), (n, (Equal.sym(Fl.Step, J.Goes(n, B, k, i), J.Goes(Nat.add(n, a), A, k, i), ends.eq(J.Goes(n, B, k, i), J.Goes(Nat.add(n, a), A, k, i),
    (%turn.goes(n, b, B, k, i, h) : J.Ends(_, J.Goes(Nat.add(n, a), A, k, i)); ends.sym(J.Goes(Nat.add(n, a), A, k, i), J.Goes(Nat.add(n, b), B, k, i), e)), h)), ({==}, Jo.le.refl(Fs.Turn.words(n, B, k, i))))))}

# what the law of a turn says
def Law(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +n: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, m => {J.Goes(m, A, k, i) == Fl.Step.wrong{} : Fl.Step}>,
    Sigma<&2, &2, Nat, +a => Sigma<&2, &2, Nat, +b => Sigma<&2, &2, J.Ends(J.Goes(Nat.add(n, a), A, k, i), J.Goes(Nat.add(n, b), B, k, i)), _ =>
      Jo.Le(Fs.Turn.words(Nat.add(n, b), B, k, i), Fs.Turn.words(Nat.add(n, a), A, k, i))>>>>

def fwd.of(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +n: Nat, h: F(Rf.is_next(J.Goes(n, A, k, i))), l: Law(A, B, k, i, n)) -> One(A, B, k, i, J.Goes(n, A, k, i), Fs.Turn.words(n, A, k, i)):
  match l:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      (+a, y) = x
      (+b, z) = y
      (e, w) = z
      fwd.go(A, B, k, i, n, a, b, h, e, w)

def bwd.of(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +n: Nat, h: F(Rf.is_next(J.Goes(n, B, k, i))), l: Law(A, B, k, i, n)) -> One(A, B, k, i, J.Goes(n, B, k, i), Fs.Turn.words(n, B, k, i)):
  match l:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      (+a, y) = x
      (+b, z) = y
      (e, _) = z
      bwd.go(A, B, k, i, n, a, b, h, e)

# Two steps
# ---------
#
# Sl.Home.blocks joins the blocks of a home, and then gives them better codes. A turn goes as the
# turn of p through both steps.

def words.more(n: Nat, +k: Nat, +bs: Bls(), t: Fl.Step) -> Jo.Le(Fs.Run.words(n, bs, t), Fs.Run.words(Nat.add(n, k), bs, t)):
  match n t:
    case 0n Fl.Step.next{+s}:
      K.le.of_zero(Fs.Run.words(k, bs, Fl.Step.next{s}))
    case 0n Fl.Step.done{+v}:
      K.le.of_zero(Fs.Run.words(k, bs, Fl.Step.done{v}))
    case 0n Fl.Step.stuck{}:
      K.le.of_zero(Fs.Run.words(k, bs, Fl.Step.stuck{}))
    case 0n Fl.Step.wrong{}:
      K.le.of_zero(Fs.Run.words(k, bs, Fl.Step.wrong{}))
    case 1n+(+m) Fl.Step.next{+s}:
      +a = Fs.State.words(s)
      +x = Fs.Run.words(m, bs, Fl.State.step(bs, s))
      +y = Fs.Run.words(Nat.add(m, k), bs, Fl.State.step(bs, s))
      Jo.max.le(a, x, Nat.max(a, y), Jo.max.l(a, y), Jo.le.trans(x, y, Nat.max(a, y), words.more(m, k, bs, Fl.State.step(bs, s)), Jo.max.r(a, y)))
    case 1n+_ Fl.Step.done{_}:
      {==}
    case 1n+_ Fl.Step.stuck{}:
      {==}
    case 1n+_ Fl.Step.wrong{}:
      {==}

def ends.is(s: Fl.Step, t: Fl.Step, e: J.Ends(s, t)) -> {Rf.is_next(s) == Rf.is_next(t) : Bool}:
  match s t:
    case Fl.Step.next{+x} Fl.Step.next{+y}:
      {==}
    case Fl.Step.next{+x} Fl.Step.done{+y}:
      Empty.absurd({Rf.is_next(Fl.Step.next{x}) == Rf.is_next(Fl.Step.done{y}) : Bool}, e)
    case Fl.Step.next{+x} Fl.Step.stuck{}:
      Empty.absurd({Rf.is_next(Fl.Step.next{x}) == Rf.is_next(Fl.Step.stuck{}) : Bool}, e)
    case Fl.Step.next{+x} Fl.Step.wrong{}:
      Empty.absurd({Rf.is_next(Fl.Step.next{x}) == Rf.is_next(Fl.Step.wrong{}) : Bool}, e)
    case Fl.Step.done{+x} Fl.Step.next{+y}:
      Empty.absurd({Rf.is_next(Fl.Step.done{x}) == Rf.is_next(Fl.Step.next{y}) : Bool}, e)
    case Fl.Step.done{+x} Fl.Step.done{+y}:
      {==}
    case Fl.Step.done{+x} Fl.Step.stuck{}:
      Empty.absurd({Rf.is_next(Fl.Step.done{x}) == Rf.is_next(Fl.Step.stuck{}) : Bool}, e)
    case Fl.Step.done{+x} Fl.Step.wrong{}:
      Empty.absurd({Rf.is_next(Fl.Step.done{x}) == Rf.is_next(Fl.Step.wrong{}) : Bool}, e)
    case Fl.Step.stuck{} Fl.Step.next{+y}:
      Empty.absurd({Rf.is_next(Fl.Step.stuck{}) == Rf.is_next(Fl.Step.next{y}) : Bool}, e)
    case Fl.Step.stuck{} Fl.Step.done{+y}:
      Empty.absurd({Rf.is_next(Fl.Step.stuck{}) == Rf.is_next(Fl.Step.done{y}) : Bool}, e)
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      {==}
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      Empty.absurd({Rf.is_next(Fl.Step.stuck{}) == Rf.is_next(Fl.Step.wrong{}) : Bool}, e)
    case Fl.Step.wrong{} Fl.Step.next{+y}:
      Empty.absurd({Rf.is_next(Fl.Step.wrong{}) == Rf.is_next(Fl.Step.next{y}) : Bool}, e)
    case Fl.Step.wrong{} Fl.Step.done{+y}:
      Empty.absurd({Rf.is_next(Fl.Step.wrong{}) == Rf.is_next(Fl.Step.done{y}) : Bool}, e)
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      Empty.absurd({Rf.is_next(Fl.Step.wrong{}) == Rf.is_next(Fl.Step.stuck{}) : Bool}, e)
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      {==}

def ends.next(s: Fl.Step, t: Fl.Step, h: {Rf.is_next(s) == True{} : Bool}, g: {Rf.is_next(t) == True{} : Bool}) -> J.Ends(s, t):
  match s t:
    case Fl.Step.next{+x} Fl.Step.next{+y}:
      Unit{}
    case Fl.Step.next{+x} Fl.Step.done{+y}:
      K.ff(J.Ends(Fl.Step.next{x}, Fl.Step.done{y}), g)
    case Fl.Step.next{+x} Fl.Step.stuck{}:
      K.ff(J.Ends(Fl.Step.next{x}, Fl.Step.stuck{}), g)
    case Fl.Step.next{+x} Fl.Step.wrong{}:
      K.ff(J.Ends(Fl.Step.next{x}, Fl.Step.wrong{}), g)
    case Fl.Step.done{+x} Fl.Step.next{+y}:
      K.ff(J.Ends(Fl.Step.done{x}, Fl.Step.next{y}), h)
    case Fl.Step.done{+x} Fl.Step.done{+y}:
      K.ff(J.Ends(Fl.Step.done{x}, Fl.Step.done{y}), h)
    case Fl.Step.done{+x} Fl.Step.stuck{}:
      K.ff(J.Ends(Fl.Step.done{x}, Fl.Step.stuck{}), h)
    case Fl.Step.done{+x} Fl.Step.wrong{}:
      K.ff(J.Ends(Fl.Step.done{x}, Fl.Step.wrong{}), h)
    case Fl.Step.stuck{} Fl.Step.next{+y}:
      K.ff(J.Ends(Fl.Step.stuck{}, Fl.Step.next{y}), h)
    case Fl.Step.stuck{} Fl.Step.done{+y}:
      K.ff(J.Ends(Fl.Step.stuck{}, Fl.Step.done{y}), h)
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      K.ff(J.Ends(Fl.Step.stuck{}, Fl.Step.stuck{}), h)
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      K.ff(J.Ends(Fl.Step.stuck{}, Fl.Step.wrong{}), h)
    case Fl.Step.wrong{} Fl.Step.next{+y}:
      K.ff(J.Ends(Fl.Step.wrong{}, Fl.Step.next{y}), h)
    case Fl.Step.wrong{} Fl.Step.done{+y}:
      K.ff(J.Ends(Fl.Step.wrong{}, Fl.Step.done{y}), h)
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      K.ff(J.Ends(Fl.Step.wrong{}, Fl.Step.stuck{}), h)
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      K.ff(J.Ends(Fl.Step.wrong{}, Fl.Step.wrong{}), h)

# a turn that goes on did so before
def next.back(z: Bool, +bs: Bls(), +k: Fun(), +i: In(), +n: Nat, +j: Nat, +q: {Rf.is_next(J.Goes(n, bs, k, i)) == z : Bool}, h: {Rf.is_next(J.Goes(Nat.add(n, j), bs, k, i)) == True{} : Bool}) -> {Rf.is_next(J.Goes(n, bs, k, i)) == True{} : Bool}:
  match z:
    case True{}:
      q
    case False{}:
      %turn.goes(n, j, bs, k, i, q) : {Rf.is_next(_) == True{} : Bool}
      h

# what recoding does to a turn (Recode/proofs/turn.bend)
def Twin(~limits: Cfg.Limits, +p: Fs.Prog) -> Rj.Twin:
  Rj.Twin{J.Mid(~limits, p), J.New(~limits, p)}

def two.of(~limits: Cfg.Limits, +p: Fs.Prog, +k: Fun(), +i: In(), +n: Nat, h: Rt.Goal(Twin(~limits, p), n, Fl.Step.next{Fs.Turn.start(k, i)}, Fl.Step.next{Fs.Turn.start(k, i)})) -> Law(J.Mid(~limits, p), J.New(~limits, p), k, i, n):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+a, Tuple{+b, Tuple{e, w}}}}:
      Inr{(a, (b, (e, w)))}

def two(~limits: Cfg.Limits, +p: Fs.Prog, +k: Fun(), +i: In(), +n: Nat) -> Law(J.Mid(~limits, p), J.New(~limits, p), k, i, n):
  two.of(~limits, p, k, i, n, Rt.turn(Twin(~limits, p), Be.each(J.Mid(~limits, p), J.New(~limits, p), Sl.Join.room(), Be.all(J.Prog.mid(~limits, p))), k, i, n))

# a turn of p joined goes wrong: so does one of p
def wrong.of(~limits: Cfg.Limits, +p: Fs.Prog, +k: Fun(), +i: In(), +n: Nat, +nn: Nat, +e: {J.Goes(n, J.Mid(~limits, p), k, i) == Fl.Step.wrong{} : Fl.Step}, l: Law(J.Raw(p), J.Mid(~limits, p), k, i, n)) -> Law(J.Raw(p), J.New(~limits, p), k, i, nn):
  match l:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+a, Tuple{+b, Tuple{+d, _}}}}:
      +s = {(%Equal.sym(Fl.Step, J.Goes(n, J.Mid(~limits, p), k, i), Fl.Step.wrong{}, e) : F(Rf.is_next(_)); {==}) : F(Rf.is_next(J.Goes(n, J.Mid(~limits, p), k, i)))}
      +t = {(%e : J.Ends(J.Goes(Nat.add(n, a), J.Raw(p), k, i), _); (%turn.goes(n, b, J.Mid(~limits, p), k, i, s) : J.Ends(J.Goes(Nat.add(n, a), J.Raw(p), k, i), _); d)) : J.Ends(J.Goes(Nat.add(n, a), J.Raw(p), k, i), Fl.Step.wrong{})}
      Inl{(Nat.add(n, a), Equal.sym(Fl.Step, Fl.Step.wrong{}, J.Goes(Nat.add(n, a), J.Raw(p), k, i), ends.eq(Fl.Step.wrong{}, J.Goes(Nat.add(n, a), J.Raw(p), k, i), ends.sym(J.Goes(Nat.add(n, a), J.Raw(p), k, i), Fl.Step.wrong{}, t), {==})))}

def wrong(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, +nn: Nat, +e: {J.Goes(n, J.Mid(~limits, p), k, i) == Fl.Step.wrong{} : Fl.Step}) -> Law(J.Raw(p), J.New(~limits, p), k, i, nn):
  wrong.of(~limits, p, k, i, n, nn, e, J.a_joined_turn_goes_the_same(~limits, p, ok, k, i, n))

# p joined ended after n + c + b steps
def step.ended(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, +c: Nat, +a: Nat, +b: Nat, +h: F(Rf.is_next(J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i))), +e: J.Ends(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i)), +w: Jo.Le(Fs.Turn.words(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i)), l: Law(J.Mid(~limits, p), J.New(~limits, p), k, i, Nat.add(Nat.add(n, c), b))) -> Law(J.Raw(p), J.New(~limits, p), k, i, n):
  match l:
    case Inl{Tuple{+m, x}}:
      wrong(~limits, p, ok, k, i, m, n, x)
    case Inr{Tuple{+a2, Tuple{+b2, Tuple{+f, +v}}}}:
      +q = {ends.eq(J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i), J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), ends.sym(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i), e), h) : {J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i) == J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i) : Fl.Step}}
      +r = {(%turn.goes(Nat.add(Nat.add(n, c), b), a2, J.Mid(~limits, p), k, i, h) : J.Ends(_, J.Goes(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(~limits, p), k, i)); f) : J.Ends(J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i), J.Goes(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(~limits, p), k, i))}
      +u = {(%turn.words(Nat.add(Nat.add(n, c), b), a2, J.Mid(~limits, p), k, i, h) : Jo.Le(Fs.Turn.words(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(~limits, p), k, i), _); v) : Jo.Le(Fs.Turn.words(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i))}
      Inr{(Nat.add(c, a), (Nat.add(c, Nat.add(b, b2)), (%K.add.assoc(n, c, a) : J.Ends(J.Goes(_, J.Raw(p), k, i), J.Goes(Nat.add(n, Nat.add(c, Nat.add(b, b2))), J.New(~limits, p), k, i));
        %K.add.assoc(n, c, Nat.add(b, b2)) : J.Ends(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), J.Goes(_, J.New(~limits, p), k, i));
        %K.add.assoc(Nat.add(n, c), b, b2) : J.Ends(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), J.Goes(_, J.New(~limits, p), k, i));
        %q : J.Ends(_, J.Goes(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(~limits, p), k, i));
        r,
        (%K.add.assoc(n, c, a) : Jo.Le(Fs.Turn.words(Nat.add(n, Nat.add(c, Nat.add(b, b2))), J.New(~limits, p), k, i), Fs.Turn.words(_, J.Raw(p), k, i));
        %K.add.assoc(n, c, Nat.add(b, b2)) : Jo.Le(Fs.Turn.words(_, J.New(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i));
        %K.add.assoc(Nat.add(n, c), b, b2) : Jo.Le(Fs.Turn.words(_, J.New(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i));
        Jo.le.trans(Fs.Turn.words(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), u, w)))))}

def step.if(~limits: Cfg.Limits, z: Bool, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, +c: Nat, +d: Nat, +a: Nat, +b: Nat, +q: {Rf.is_next(J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i)) == z : Bool}, +e: J.Ends(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i)), +w: Jo.Le(Fs.Turn.words(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i)), +e2: J.Ends(J.Goes(Nat.add(n, c), J.Mid(~limits, p), k, i), J.Goes(Nat.add(n, d), J.New(~limits, p), k, i)), +w2: Jo.Le(Fs.Turn.words(Nat.add(n, d), J.New(~limits, p), k, i), Fs.Turn.words(Nat.add(n, c), J.Mid(~limits, p), k, i))) -> Law(J.Raw(p), J.New(~limits, p), k, i, n):
  match z:
    case True{}:
      +x = {next.back(Rf.is_next(J.Goes(Nat.add(n, c), J.Mid(~limits, p), k, i)), J.Mid(~limits, p), k, i, Nat.add(n, c), b, {==}, q) : {Rf.is_next(J.Goes(Nat.add(n, c), J.Mid(~limits, p), k, i)) == True{} : Bool}}
      +y = {(%ends.is(J.Goes(Nat.add(n, c), J.Mid(~limits, p), k, i), J.Goes(Nat.add(n, d), J.New(~limits, p), k, i), e2) : {_ == True{} : Bool}; x) : {Rf.is_next(J.Goes(Nat.add(n, d), J.New(~limits, p), k, i)) == True{} : Bool}}
      +v = {(%Equal.sym(Bool, Rf.is_next(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i)), Rf.is_next(J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i)), ends.is(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i), e)) : {_ == True{} : Bool}; q) : {Rf.is_next(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i)) == True{} : Bool}}
      Inr{(Nat.add(c, a), (d, (%K.add.assoc(n, c, a) : J.Ends(J.Goes(_, J.Raw(p), k, i), J.Goes(Nat.add(n, d), J.New(~limits, p), k, i));
        ends.next(J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), J.Goes(Nat.add(n, d), J.New(~limits, p), k, i), v, y),
        (%K.add.assoc(n, c, a) : Jo.Le(Fs.Turn.words(Nat.add(n, d), J.New(~limits, p), k, i), Fs.Turn.words(_, J.Raw(p), k, i));
        Jo.le.trans(Fs.Turn.words(Nat.add(n, d), J.New(~limits, p), k, i), Fs.Turn.words(Nat.add(n, c), J.Mid(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), w2, Jo.le.trans(Fs.Turn.words(Nat.add(n, c), J.Mid(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), words.more(Nat.add(n, c), b, J.Mid(~limits, p), Fl.Step.next{Fs.Turn.start(k, i)}), w))))))}
    case False{}:
      step.ended(~limits, p, ok, k, i, n, c, a, b, q, e, w, two(~limits, p, k, i, Nat.add(Nat.add(n, c), b)))

def step.one(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, +c: Nat, +d: Nat, +e2: J.Ends(J.Goes(Nat.add(n, c), J.Mid(~limits, p), k, i), J.Goes(Nat.add(n, d), J.New(~limits, p), k, i)), +w2: Jo.Le(Fs.Turn.words(Nat.add(n, d), J.New(~limits, p), k, i), Fs.Turn.words(Nat.add(n, c), J.Mid(~limits, p), k, i)), l: Law(J.Raw(p), J.Mid(~limits, p), k, i, Nat.add(n, c))) -> Law(J.Raw(p), J.New(~limits, p), k, i, n):
  match l:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+a, Tuple{+b, Tuple{+e, +w}}}}:
      step.if(~limits, Rf.is_next(J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(~limits, p), k, i)), p, ok, k, i, n, c, d, a, b, {==}, e, w, e2, w2)

def step.of(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, l: Law(J.Mid(~limits, p), J.New(~limits, p), k, i, n)) -> Law(J.Raw(p), J.New(~limits, p), k, i, n):
  match l:
    case Inl{Tuple{+m, x}}:
      wrong(~limits, p, ok, k, i, m, n, x)
    case Inr{Tuple{+c, Tuple{+d, Tuple{+e, +w}}}}:
      step.one(~limits, p, ok, k, i, n, c, d, e, w, J.a_joined_turn_goes_the_same(~limits, p, ok, k, i, Nat.add(n, c)))

# FACT: a turn of what Select compiles goes as the turn of p
def step(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat) -> Law(J.Raw(p), J.New(~limits, p), k, i, n):
  step.of(~limits, p, ok, k, i, n, two(~limits, p, k, i, n))

# All turns
# ---------

# the same as One, for the turns after one that ended with t
def All(+A: Bls(), +B: Bls(), +rs: Rs(), +t: Fs.Turn, +e: Nt.End, +w: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, m => {Fs.Flow.turns(rs, t, m, A) == Nt.End.wrong{} : Nt.End}>,
    Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, b => K.P2({Fs.Flow.turns(rs, t, a, A) == e : Nt.End}, K.P2({Fs.Flow.turns(rs, t, b, B) == e : Nt.End}, Jo.Le(Fs.Flow.turns.words(rs, t, b, B), w)))>>>

# and for a turn and those after it
def Whole(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +rs: Rs(), +e: Nt.End, +w: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, m => {Fs.Flow.turns(rs, Fs.Flow.turn(m, A, k, i), m, A) == Nt.End.wrong{} : Nt.End}>,
    Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, b => K.P2({Fs.Flow.turns(rs, Fs.Flow.turn(a, A, k, i), a, A) == e : Nt.End}, K.P2({Fs.Flow.turns(rs, Fs.Flow.turn(b, B, k, i), b, B) == e : Nt.End},
      Jo.Le(Nat.max(Fs.Turn.words(b, B, k, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(b, B, k, i), b, B)), w)))>>>

def wrong.turns(rs: Rs(), -n: Nat, -bs: Bls()) -> {Fs.Flow.turns(rs, Fs.Turn.wrong{}, n, bs) == Nt.End.wrong{} : Nt.End}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def goes.wrong(+A: Bls(), +k: Fun(), +i: In(), +rs: Rs(), +m: Nat, e: {J.Goes(m, A, k, i) == Fl.Step.wrong{} : Fl.Step}) -> {Fs.Flow.turns(rs, Fs.Flow.turn(m, A, k, i), m, A) == Nt.End.wrong{} : Nt.End}:
  %Equal.sym(Fl.Step, J.Goes(m, A, k, i), Fl.Step.wrong{}, e) : {Fs.Flow.turns(rs, Fs.Step.turn(_), m, A) == Nt.End.wrong{} : Nt.End}
  wrong.turns(rs, m, A)

def not.next(+t: Fl.Step, +s: Fl.Step, e: {t == s : Fl.Step}, h: F(Rf.is_next(s))) -> F(Rf.is_next(t)):
  %Equal.sym(Fl.Step, t, s, e) : F(Rf.is_next(_))
  h

def not.more(+t: Nt.End, +s: Nt.End, e: {t == s : Nt.End}, h: F(Rf.End.is_more(s))) -> F(Rf.End.is_more(t)):
  %Equal.sym(Nt.End, t, s, e) : F(Rf.End.is_more(_))
  h

# a turn of a steps, and those after it of b steps: a + b steps serve both
def sum(+A: Bls(), +k: Fun(), +i: In(), +rs: Rs(), +s: Fl.Step, +e: Nt.End, +a: Nat, +b: Nat, +hs: F(Rf.is_next(s)), +he: F(Rf.End.is_more(e)), +x: {J.Goes(a, A, k, i) == s : Fl.Step}, +y: {Fs.Flow.turns(rs, Fs.Step.turn(s), b, A) == e : Nt.End}) ->
  {Fs.Flow.turns(rs, Fs.Flow.turn(Nat.add(a, b), A, k, i), Nat.add(a, b), A) == e : Nt.End}:
  %Equal.sym(Fl.Step, J.Goes(Nat.add(a, b), A, k, i), s, Equal.trans(Fl.Step, J.Goes(Nat.add(a, b), A, k, i), J.Goes(a, A, k, i), s, turn.goes(a, b, A, k, i, not.next(J.Goes(a, A, k, i), s, x, hs)), x)) :
    {Fs.Flow.turns(rs, Fs.Step.turn(_), Nat.add(a, b), A) == e : Nt.End}
  %K.add.comm(b, a) : {Fs.Flow.turns(rs, Fs.Step.turn(s), _, A) == e : Nt.End}
  Equal.trans(Nt.End, Fs.Flow.turns(rs, Fs.Step.turn(s), Nat.add(b, a), A), Fs.Flow.turns(rs, Fs.Step.turn(s), b, A), e, Rf.turns.stays(rs, Fs.Step.turn(s), b, a, A, not.more(Fs.Flow.turns(rs, Fs.Step.turn(s), b, A), e, y, he)), y)

def sum.words(+A: Bls(), +k: Fun(), +i: In(), +rs: Rs(), +s: Fl.Step, +e: Nt.End, +a: Nat, +b: Nat, +v: Nat, +w: Nat, +hs: F(Rf.is_next(s)), +he: F(Rf.End.is_more(e)), +x: {J.Goes(a, A, k, i) == s : Fl.Step}, +y: {Fs.Flow.turns(rs, Fs.Step.turn(s), b, A) == e : Nt.End},
  lv: Jo.Le(Fs.Turn.words(a, A, k, i), v), lw: Jo.Le(Fs.Flow.turns.words(rs, Fs.Step.turn(s), b, A), w)) ->
  Jo.Le(Nat.max(Fs.Turn.words(Nat.add(a, b), A, k, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(Nat.add(a, b), A, k, i), Nat.add(a, b), A)), Nat.max(v, w)):
  +nx = not.next(J.Goes(a, A, k, i), s, x, hs)
  %Equal.sym(Fl.Step, J.Goes(Nat.add(a, b), A, k, i), s, Equal.trans(Fl.Step, J.Goes(Nat.add(a, b), A, k, i), J.Goes(a, A, k, i), s, turn.goes(a, b, A, k, i, nx), x)) :
    Jo.Le(Nat.max(Fs.Turn.words(Nat.add(a, b), A, k, i), Fs.Flow.turns.words(rs, Fs.Step.turn(_), Nat.add(a, b), A)), Nat.max(v, w))
  %Equal.sym(Nat, Fs.Turn.words(Nat.add(a, b), A, k, i), Fs.Turn.words(a, A, k, i), turn.words(a, b, A, k, i, nx)) :
    Jo.Le(Nat.max(_, Fs.Flow.turns.words(rs, Fs.Step.turn(s), Nat.add(a, b), A)), Nat.max(v, w))
  %K.add.comm(b, a) : Jo.Le(Nat.max(Fs.Turn.words(a, A, k, i), Fs.Flow.turns.words(rs, Fs.Step.turn(s), _, A)), Nat.max(v, w))
  %Equal.sym(Nat, Fs.Flow.turns.words(rs, Fs.Step.turn(s), Nat.add(b, a), A), Fs.Flow.turns.words(rs, Fs.Step.turn(s), b, A), turns.words(rs, Fs.Step.turn(s), b, a, A, not.more(Fs.Flow.turns(rs, Fs.Step.turn(s), b, A), e, y, he))) :
    Jo.Le(Nat.max(Fs.Turn.words(a, A, k, i), _), Nat.max(v, w))
  Jo.max.le(Fs.Turn.words(a, A, k, i), Fs.Flow.turns.words(rs, Fs.Step.turn(s), b, A), Nat.max(v, w), Jo.le.trans(Fs.Turn.words(a, A, k, i), v, Nat.max(v, w), lv, Jo.max.l(v, w)),
    Jo.le.trans(Fs.Flow.turns.words(rs, Fs.Step.turn(s), b, A), w, Nat.max(v, w), lw, Jo.max.r(v, w)))

# one turn that ends with s, and then those after it
def both(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +rs: Rs(), +s: Fl.Step, +e: Nt.End, +v: Nat, +w: Nat, +hs: F(Rf.is_next(s)), +he: F(Rf.End.is_more(e)), one: One(A, B, k, i, s, v), all: All(A, B, rs, Fs.Step.turn(s), e, w)) -> Whole(A, B, k, i, rs, e, Nat.max(v, w)):
  match one all:
    case Inl{x} _:
      (+m, q) = x
      Inl{(m, goes.wrong(A, k, i, rs, m, q))}
    case Inr{Tuple{+a, Tuple{_, Tuple{q, _}}}} Inl{Tuple{+n, r}}:
      Inl{(Nat.add(a, n), sum(A, k, i, rs, s, Nt.End.wrong{}, a, n, hs, {==}, q, r))}
    case Inr{Tuple{+a, Tuple{+b, Tuple{q, Tuple{+q2, lv}}}}} Inr{Tuple{+c, Tuple{+d, Tuple{r, Tuple{+r2, lw}}}}}:
      Inr{(Nat.add(a, c), (Nat.add(b, d), (sum(A, k, i, rs, s, e, a, c, hs, he, q, r), (sum(B, k, i, rs, s, e, b, d, hs, he, q2, r2), sum.words(B, k, i, rs, s, e, b, d, v, w, hs, he, q2, r2, lv, lw)))))}

# the host has the answer r to the request q
def ask(+A: Bls(), +B: Bls(), +q: In(), +f: Fl.Val, +r: In(), +rest: Rs(), +e: Nt.End, +w: Nat, h: Whole(A, B, Some{f}, r, rest, e, w)) -> All(A, B, Con{r, rest}, Fs.Turn.ask{q, f}, Nt.End.after(q, e), w):
  match h:
    case Inl{x}:
      (+m, y) = x
      Inl{(m, Equal.cong(Nt.End, Nt.End, z => Nt.End.after(q, z), Fs.Flow.turns(rest, Fs.Flow.turn(m, A, Some{f}, r), m, A), Nt.End.wrong{}, y))}
    case Inr{x}:
      (+a, x1) = x
      (+b, x2) = x1
      (y, x3) = x2
      (z, l) = x3
      Inr{(a, (b, (Equal.cong(Nt.End, Nt.End, u => Nt.End.after(q, u), Fs.Flow.turns(rest, Fs.Flow.turn(a, A, Some{f}, r), a, A), e, y), (Equal.cong(Nt.End, Nt.End, u => Nt.End.after(q, u), Fs.Flow.turns(rest, Fs.Flow.turn(b, B, Some{f}, r), b, B), e, z), l))))}

# no answer is asked for: then no turn follows
def same(+A: Bls(), +B: Bls(), +rs: Rs(), +t: Fs.Turn, +e: Nt.End, x: {Fs.Flow.turns(rs, t, 0n, A) == e : Nt.End}, y: {Fs.Flow.turns(rs, t, 0n, B) == e : Nt.End}, l: {Fs.Flow.turns.words(rs, t, 0n, B) == 0n : Nat}) -> All(A, B, rs, t, e, 0n):
  Inr{(0n, (0n, (x, (y, (%Equal.sym(Nat, Fs.Flow.turns.words(rs, t, 0n, B), 0n, l) : Jo.Le(_, 0n); {==})))))}

# from the runs of p
def fwd.one(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, h: F(Rf.is_next(J.Goes(n, J.Raw(p), k, i)))) -> One(J.Raw(p), J.New(~limits, p), k, i, J.Goes(n, J.Raw(p), k, i), Fs.Turn.words(n, J.Raw(p), k, i)):
  fwd.of(J.Raw(p), J.New(~limits, p), k, i, n, h, step(~limits, p, ok, k, i, n))

def fwd.turns(~limits: Cfg.Limits, rs: Rs(), t: Fs.Turn, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +m: Nat, +h: F(Rf.End.is_more(Fs.Flow.turns(rs, t, m, J.Raw(p))))) -> All(J.Raw(p), J.New(~limits, p), rs, t, Fs.Flow.turns(rs, t, m, J.Raw(p)), Fs.Flow.turns.words(rs, t, m, J.Raw(p))):
  match rs t:
    case Nil{} Fs.Turn.halt{+o}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.halt{o}, Fs.Flow.turns(Nil{}, Fs.Turn.halt{o}, m, J.Raw(p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.ask{+q, +f}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.ask{q, f}, Fs.Flow.turns(Nil{}, Fs.Turn.ask{q, f}, m, J.Raw(p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.none{}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.none{}, Fs.Flow.turns(Nil{}, Fs.Turn.none{}, m, J.Raw(p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.wrong{}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.wrong{}, Fs.Flow.turns(Nil{}, Fs.Turn.wrong{}, m, J.Raw(p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.more{}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.more{}, Fs.Flow.turns(Nil{}, Fs.Turn.more{}, m, J.Raw(p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.halt{+o}:
      same(J.Raw(p), J.New(~limits, p), Con{r, rest}, Fs.Turn.halt{o}, Fs.Flow.turns(Con{r, rest}, Fs.Turn.halt{o}, m, J.Raw(p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.ask{+q, +f}:
      +s = J.Goes(m, J.Raw(p), Some{f}, r)
      +e = Fs.Flow.turns(rest, Fs.Step.turn(s), m, J.Raw(p))
      +he = {Rf.after.more(q, e, h) : F(Rf.End.is_more(e))}
      +hs = {Rf.step.next(s, Rf.turns.more(rest, Fs.Step.turn(s), m, J.Raw(p), he)) : F(Rf.is_next(s))}
      ask(J.Raw(p), J.New(~limits, p), q, f, r, rest, e, Nat.max(Fs.Turn.words(m, J.Raw(p), Some{f}, r), Fs.Flow.turns.words(rest, Fs.Step.turn(s), m, J.Raw(p))),
        both(J.Raw(p), J.New(~limits, p), Some{f}, r, rest, s, e, Fs.Turn.words(m, J.Raw(p), Some{f}, r), Fs.Flow.turns.words(rest, Fs.Step.turn(s), m, J.Raw(p)), hs, he, fwd.one(~limits, p, ok, Some{f}, r, m, hs), fwd.turns(~limits, rest, Fs.Step.turn(s), p, ok, m, he)))
    case Con{+r, +rest} Fs.Turn.none{}:
      same(J.Raw(p), J.New(~limits, p), Con{r, rest}, Fs.Turn.none{}, Fs.Flow.turns(Con{r, rest}, Fs.Turn.none{}, m, J.Raw(p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.wrong{}:
      same(J.Raw(p), J.New(~limits, p), Con{r, rest}, Fs.Turn.wrong{}, Fs.Flow.turns(Con{r, rest}, Fs.Turn.wrong{}, m, J.Raw(p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.more{}:
      same(J.Raw(p), J.New(~limits, p), Con{r, rest}, Fs.Turn.more{}, Fs.Flow.turns(Con{r, rest}, Fs.Turn.more{}, m, J.Raw(p)), {==}, {==}, {==})

def fwd.run(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +rs: Rs(), +m: Nat, +h: F(Rf.End.is_more(Fs.Flow.turns(rs, Fs.Flow.turn(m, J.Raw(p), k, i), m, J.Raw(p))))) ->
  Whole(J.Raw(p), J.New(~limits, p), k, i, rs, Fs.Flow.turns(rs, Fs.Flow.turn(m, J.Raw(p), k, i), m, J.Raw(p)), Nat.max(Fs.Turn.words(m, J.Raw(p), k, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(m, J.Raw(p), k, i), m, J.Raw(p)))):
  +s = J.Goes(m, J.Raw(p), k, i)
  +hs = {Rf.step.next(s, Rf.turns.more(rs, Fs.Step.turn(s), m, J.Raw(p), h)) : F(Rf.is_next(s))}
  both(J.Raw(p), J.New(~limits, p), k, i, rs, s, Fs.Flow.turns(rs, Fs.Step.turn(s), m, J.Raw(p)), Fs.Turn.words(m, J.Raw(p), k, i), Fs.Flow.turns.words(rs, Fs.Step.turn(s), m, J.Raw(p)), hs, h, fwd.one(~limits, p, ok, k, i, m, hs), fwd.turns(~limits, rs, Fs.Step.turn(s), p, ok, m, h))

# from the runs of p joined
def bwd.one(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, h: F(Rf.is_next(J.Goes(n, J.New(~limits, p), k, i)))) -> One(J.Raw(p), J.New(~limits, p), k, i, J.Goes(n, J.New(~limits, p), k, i), Fs.Turn.words(n, J.New(~limits, p), k, i)):
  bwd.of(J.Raw(p), J.New(~limits, p), k, i, n, h, step(~limits, p, ok, k, i, n))

def bwd.turns(~limits: Cfg.Limits, rs: Rs(), t: Fs.Turn, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +m: Nat, +h: F(Rf.End.is_more(Fs.Flow.turns(rs, t, m, J.New(~limits, p))))) -> All(J.Raw(p), J.New(~limits, p), rs, t, Fs.Flow.turns(rs, t, m, J.New(~limits, p)), Fs.Flow.turns.words(rs, t, m, J.New(~limits, p))):
  match rs t:
    case Nil{} Fs.Turn.halt{+o}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.halt{o}, Fs.Flow.turns(Nil{}, Fs.Turn.halt{o}, m, J.New(~limits, p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.ask{+q, +f}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.ask{q, f}, Fs.Flow.turns(Nil{}, Fs.Turn.ask{q, f}, m, J.New(~limits, p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.none{}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.none{}, Fs.Flow.turns(Nil{}, Fs.Turn.none{}, m, J.New(~limits, p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.wrong{}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.wrong{}, Fs.Flow.turns(Nil{}, Fs.Turn.wrong{}, m, J.New(~limits, p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.more{}:
      same(J.Raw(p), J.New(~limits, p), Nil{}, Fs.Turn.more{}, Fs.Flow.turns(Nil{}, Fs.Turn.more{}, m, J.New(~limits, p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.halt{+o}:
      same(J.Raw(p), J.New(~limits, p), Con{r, rest}, Fs.Turn.halt{o}, Fs.Flow.turns(Con{r, rest}, Fs.Turn.halt{o}, m, J.New(~limits, p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.ask{+q, +f}:
      +s = J.Goes(m, J.New(~limits, p), Some{f}, r)
      +e = Fs.Flow.turns(rest, Fs.Step.turn(s), m, J.New(~limits, p))
      +he = {Rf.after.more(q, e, h) : F(Rf.End.is_more(e))}
      +hs = {Rf.step.next(s, Rf.turns.more(rest, Fs.Step.turn(s), m, J.New(~limits, p), he)) : F(Rf.is_next(s))}
      ask(J.Raw(p), J.New(~limits, p), q, f, r, rest, e, Nat.max(Fs.Turn.words(m, J.New(~limits, p), Some{f}, r), Fs.Flow.turns.words(rest, Fs.Step.turn(s), m, J.New(~limits, p))),
        both(J.Raw(p), J.New(~limits, p), Some{f}, r, rest, s, e, Fs.Turn.words(m, J.New(~limits, p), Some{f}, r), Fs.Flow.turns.words(rest, Fs.Step.turn(s), m, J.New(~limits, p)), hs, he, bwd.one(~limits, p, ok, Some{f}, r, m, hs), bwd.turns(~limits, rest, Fs.Step.turn(s), p, ok, m, he)))
    case Con{+r, +rest} Fs.Turn.none{}:
      same(J.Raw(p), J.New(~limits, p), Con{r, rest}, Fs.Turn.none{}, Fs.Flow.turns(Con{r, rest}, Fs.Turn.none{}, m, J.New(~limits, p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.wrong{}:
      same(J.Raw(p), J.New(~limits, p), Con{r, rest}, Fs.Turn.wrong{}, Fs.Flow.turns(Con{r, rest}, Fs.Turn.wrong{}, m, J.New(~limits, p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.more{}:
      same(J.Raw(p), J.New(~limits, p), Con{r, rest}, Fs.Turn.more{}, Fs.Flow.turns(Con{r, rest}, Fs.Turn.more{}, m, J.New(~limits, p)), {==}, {==}, {==})

def bwd.run(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +rs: Rs(), +m: Nat, +h: F(Rf.End.is_more(Fs.Flow.turns(rs, Fs.Flow.turn(m, J.New(~limits, p), k, i), m, J.New(~limits, p))))) ->
  Whole(J.Raw(p), J.New(~limits, p), k, i, rs, Fs.Flow.turns(rs, Fs.Flow.turn(m, J.New(~limits, p), k, i), m, J.New(~limits, p)), Nat.max(Fs.Turn.words(m, J.New(~limits, p), k, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(m, J.New(~limits, p), k, i), m, J.New(~limits, p)))):
  +s = J.Goes(m, J.New(~limits, p), k, i)
  +hs = {Rf.step.next(s, Rf.turns.more(rs, Fs.Step.turn(s), m, J.New(~limits, p), h)) : F(Rf.is_next(s))}
  both(J.Raw(p), J.New(~limits, p), k, i, rs, s, Fs.Flow.turns(rs, Fs.Step.turn(s), m, J.New(~limits, p)), Fs.Turn.words(m, J.New(~limits, p), k, i), Fs.Flow.turns.words(rs, Fs.Step.turn(s), m, J.New(~limits, p)), hs, h, bwd.one(~limits, p, ok, k, i, m, hs), bwd.turns(~limits, rs, Fs.Step.turn(s), p, ok, m, h))

# Runs
# ----

# how a run of p ends, a run of p joined ends, in no more words; or a run of p goes wrong
def whole.fwd(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +h: F(Rf.End.is_more(Fs.Flow.run(m, p, i, rs)))) -> Whole(J.Raw(p), J.New(~limits, p), None{}, i, rs, Fs.Flow.run(m, p, i, rs), Fs.Flow.words(m, p, i, rs)):
  fwd.run(~limits, p, ok, None{}, i, rs, m, h)

def whole.bwd(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +h: F(Rf.End.is_more(Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs)))) -> Whole(J.Raw(p), J.New(~limits, p), None{}, i, rs, Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs), Fs.Flow.words(m, J.Prog.join(~limits, p), i, rs)):
  bwd.run(~limits, p, ok, None{}, i, rs, m, h)

# a run of p that ended is not wrong after another number of steps
def end.one(+p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat, +n: Nat, +h: F(Rf.End.is_more(Fs.Flow.run(m, p, i, rs))), +w: {Fs.Flow.run(n, p, i, rs) == Nt.End.wrong{} : Nt.End}) -> {Fs.Flow.run(m, p, i, rs) == Nt.End.wrong{} : Nt.End}:
  +bs = Fs.Prog.blocks(p)
  Equal.trans(Nt.End, Fs.Flow.run(m, p, i, rs), Fs.Flow.run(Nat.add(m, n), p, i, rs), Nt.End.wrong{}, Equal.sym(Nt.End, Fs.Flow.run(Nat.add(m, n), p, i, rs), Fs.Flow.run(m, p, i, rs), Rf.flow.stays(m, n, bs, None{}, i, rs, h)),
    (%K.add.comm(n, m) : {Fs.Flow.run(_, p, i, rs) == Nt.End.wrong{} : Nt.End};
      Equal.trans(Nt.End, Fs.Flow.run(Nat.add(n, m), p, i, rs), Fs.Flow.run(n, p, i, rs), Nt.End.wrong{}, Rf.flow.stays(n, m, bs, None{}, i, rs, not.more(Fs.Flow.run(n, p, i, rs), Nt.End.wrong{}, w, {==})), w)))

def said.more(e: Nt.End, h: Jo.T(Ss.End.is_said(e))) -> F(Rf.End.is_more(e)):
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      K.ff(F(True{}), h)

def Says(~limits: Cfg.Limits, +p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat) -> Data:
  Sigma<&2, &2, Nat, n => K.P2({Fs.Flow.run(n, J.Prog.join(~limits, p), i, rs) == Fs.Flow.run(m, p, i, rs) : Nt.End}, Jo.Le(Fs.Flow.words(n, J.Prog.join(~limits, p), i, rs), Fs.Flow.words(m, p, i, rs)))>

def says.of(~limits: Cfg.Limits, +p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat, +said: Jo.T(Ss.End.is_said(Fs.Flow.run(m, p, i, rs))), h: Whole(J.Raw(p), J.New(~limits, p), None{}, i, rs, Fs.Flow.run(m, p, i, rs), Fs.Flow.words(m, p, i, rs))) -> Says(~limits, p, i, rs, m):
  match h:
    case Inl{x}:
      (+n, w) = x
      K.ff(Says(~limits, p, i, rs, m), (%end.one(p, i, rs, m, n, said.more(Fs.Flow.run(m, p, i, rs), said), w) : Jo.T(Ss.End.is_said(_)); said))
    case Inr{x}:
      (_, x1) = x
      (+b, x2) = x1
      (_, x3) = x2
      (b, x3)

# LAW: what a run of p says, a run of p joined says too, in no more words
def says(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +said: Jo.T(Ss.End.is_said(Fs.Flow.run(m, p, i, rs)))) -> Says(~limits, p, i, rs, m):
  says.of(~limits, p, i, rs, m, said, whole.fwd(~limits, p, ok, i, rs, m, said.more(Fs.Flow.run(m, p, i, rs), said)))

def Back(~limits: Cfg.Limits, +p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat) -> Data:
  Sigma<&2, &2, Nat, n => {Fs.Flow.run(n, p, i, rs) == Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs) : Nt.End}>

def back.of(~limits: Cfg.Limits, +p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat, safe: Fs.Safe(p, i, rs), h: Whole(J.Raw(p), J.New(~limits, p), None{}, i, rs, Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs), Fs.Flow.words(m, J.Prog.join(~limits, p), i, rs))) -> Back(~limits, p, i, rs, m):
  match h:
    case Inl{x}:
      (+n, w) = x
      Empty.absurd(Back(~limits, p, i, rs, m), safe(~limits, n, w))
    case Inr{x}:
      (+a, x1) = x
      (_, x2) = x1
      (y, _) = x2
      (a, y)

# LAW: how a run of p joined ends, a run of p ends when it is never wrong
def back(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, safe: Fs.Safe(p, i, rs), h: F(Rf.End.is_more(Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs)))) -> Back(~limits, p, i, rs, m):
  back.of(~limits, p, i, rs, m, safe, whole.bwd(~limits, p, ok, i, rs, m, h))

def never.of(~limits: Cfg.Limits, +p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat, safe: Fs.Safe(p, i, rs), +w: {Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs) == Nt.End.wrong{} : Nt.End}, h: Whole(J.Raw(p), J.New(~limits, p), None{}, i, rs, Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs), Fs.Flow.words(m, J.Prog.join(~limits, p), i, rs))) -> Empty:
  match h:
    case Inl{x}:
      (+n, v) = x
      safe(~limits, n, v)
    case Inr{x}:
      (+a, x1) = x
      (_, x2) = x1
      (y, _) = x2
      safe(~limits, a, Equal.trans(Nt.End, Fs.Flow.run(a, p, i, rs), Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs), Nt.End.wrong{}, y, w))

def never(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, s: Fs.Safe(p, i, rs), +w: {Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs) == Nt.End.wrong{} : Nt.End}) -> Empty:
  never.of(~limits, p, i, rs, m, s, w, whole.bwd(~limits, p, ok, i, rs, m, not.more(Fs.Flow.run(m, J.Prog.join(~limits, p), i, rs), Nt.End.wrong{}, w, {==})))

# LAW: when no run of p is wrong, no run of p joined is
def safe(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Jo.T(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), s: Fs.Safe(p, i, rs)) -> Fs.Safe(J.Prog.join(~limits, p), i, rs):
  +m => +w => never(~limits, p, ok, i, rs, m, s, w)
