# selection: the run in Flow, step by step
# ========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_mem.bend as M
import ../../../Shared/proofs/arith.bend as A
import ./walk_flow.bend as Swalk_f

# Steps
# -----

def is_next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

# a step that goes on for ever is where it was
def run.end(n: Nat, -bs: List<&2, Fl.Block>, t: Fl.Step, h: K.No(is_next(t))) -> {Fl.State.run(n, bs, t) == t : Fl.Step}:
  match n t:
    case 0n Fl.Step.next{_}:
      {==}
    case 1n+(+m) Fl.Step.next{_}:
      K.ft({Fl.State.run(1n+m, bs, t) == t : Fl.Step}, h)
    case _ Fl.Step.done{_}:
      {==}
    case _ Fl.Step.stuck{}:
      {==}
    case _ Fl.Step.wrong{}:
      {==}
# a run that ended after m steps ends so after more
def run.stays(+m: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, h: K.No(is_next(Fl.State.run(m, bs, t)))) -> {Fl.State.run(Nat.add(m, k), bs, t) == Fl.State.run(m, bs, t) : Fl.Step}:
  %run.end(k, bs, Fl.State.run(m, bs, t), h) : {Fl.State.run(Nat.add(m, k), bs, t) == _ : Fl.Step}
  Swalk_f.run.add(m, k, bs, t)

# from a state s on the way, whose next step is u
def run.on(+i: Nat, +j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(bs, s) == u : Fl.Step}) -> {Fl.State.run(Nat.add(i, 1n+j), bs, t) == Fl.State.run(j, bs, u) : Fl.Step}:
  -t1 = Fl.State.run(j, bs, Fl.State.step(bs, s))
  %g : {Fl.State.run(Nat.add(i, 1n+j), bs, t) == Fl.State.run(j, bs, _) : Fl.Step}
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, 1n+j), bs, t), Fl.State.run(1n+j, bs, Fl.State.run(i, bs, t)), t1, Swalk_f.run.add(i, 1n+j, bs, t),
    (%Equal.sym(Fl.Step, Fl.State.run(i, bs, t), Fl.Step.next{s}, e) : {Fl.State.run(1n+j, bs, _) == t1 : Fl.Step}; {==}))

def no.next(-g: Type, +t: Fl.Step, +s: Fl.State, h: K.No(is_next(t)), e: {t == Fl.Step.next{s} : Fl.Step}) -> g:
  K.ft(g, (%e : K.No(is_next(_)); h))

# a run that ended after m steps passed the state s before, whose next step is u: j steps
# are left
def Left(+m: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +u: Fl.Step) -> Data:
  Hp.Ex(Nat, j => Gc.And({m == Nat.add(i, 1n+j) : Nat}, {Fl.State.run(j, bs, u) == Fl.State.run(m, bs, t) : Fl.Step}))

def left.at(+j: Nat, +m: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(bs, s) == u : Fl.Step}, +q: {m == Nat.add(i, 1n+j) : Nat}) -> Left(m, i, bs, t, u):
  (j, (q, (%Equal.sym(Nat, m, Nat.add(i, 1n+j), q) : {Fl.State.run(j, bs, u) == Fl.State.run(_, bs, t) : Fl.Step}; Equal.sym(Fl.Step, Fl.State.run(Nat.add(i, 1n+j), bs, t), Fl.State.run(j, bs, u), run.on(i, j, bs, t, s, u, e, g)))))

def left(+m: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, +e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(bs, s) == u : Fl.Step}, +over: K.No(is_next(Fl.State.run(m, bs, t)))) -> Left(m, i, bs, t, u):
  {\{Inl: +le => left.at(Nat.sub(m, 1n+i), m, i, bs, t, s, u, e, g, Equal.trans(Nat, m, 1n+Nat.add(i, Nat.sub(m, 1n+i)), Nat.add(i, 1n+Nat.sub(m, 1n+i)), Equal.sym(Nat, Nat.add(1n+i, Nat.sub(m, 1n+i)), m, K.le.sub(1n+i, m, le)), Equal.sym(Nat, Nat.add(i, 1n+Nat.sub(m, 1n+i)), 1n+Nat.add(i, Nat.sub(m, 1n+i)), K.add.succ(i, Nat.sub(m, 1n+i))))); \{Inr: +le => no.next(Left(m, i, bs, t, u), Fl.State.run(i, bs, t), s, (%K.le.sub(m, i, le) : K.No(is_next(Fl.State.run(_, bs, t))); %Equal.sym(Fl.Step, Fl.State.run(Nat.add(m, Nat.sub(i, m)), bs, t), Fl.State.run(m, bs, t), run.stays(m, Nat.sub(i, m), bs, t, over)) : K.No(is_next(_)); over), e); \{}}} : @o2: Gc.Alt(Gc.Le(1n+i, m), Gc.Le(1n+m, 1n+i)) -> Left(m, i, bs, t, u)}(M.le.or(1n+i, m))

# Words
# -----

# the words of a state on the way, and of the rest of the run, are among those of the run
def Within(+w: Nat, +j: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State) -> Data:
  Gc.And(Gc.Le(Fs.State.words(s), w), Gc.Le(Fs.Run.words(j, bs, Fl.State.step(bs, s)), w))

def within.up(+j: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, +a: Nat, +w: Nat, h: Within(w, j, bs, s)) -> Within(Nat.max(a, w), j, bs, s):
  (l, g) = h
  (K.le.trans(Fs.State.words(s), w, Nat.max(a, w), l, A.max.r(a, w)), K.le.trans(Fs.Run.words(j, bs, Fl.State.step(bs, s)), w, Nat.max(a, w), g, A.max.r(a, w)))

def within(i: Nat, +j: Nat, +bs: List<&2, Fl.Block>, t: Fl.Step, +s: Fl.State, e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}) -> Within(Fs.Run.words(Nat.add(i, 1n+j), bs, t), j, bs, s):
  match i t:
    case 0n +t0:
      %Equal.sym(Fl.Step, t0, Fl.Step.next{s}, e) : Within(Fs.Run.words(1n+j, bs, _), j, bs, s)
      (A.max.l(Fs.State.words(s), Fs.Run.words(j, bs, Fl.State.step(bs, s))), A.max.r(Fs.State.words(s), Fs.Run.words(j, bs, Fl.State.step(bs, s))))
    case 1n+(+p) Fl.Step.next{+t0}:
      within.up(j, bs, s, Fs.State.words(t0), Fs.Run.words(Nat.add(p, 1n+j), bs, Fl.State.step(bs, t0)), within(p, j, bs, Fl.State.step(bs, t0), s, e))
    case 1n+(_) Fl.Step.done{+v}:
      no.next(Within(0n, j, bs, s), t, s, {==}, e)
    case 1n+(_) Fl.Step.stuck{}:
      no.next(Within(0n, j, bs, s), t, s, {==}, e)
    case 1n+(_) Fl.Step.wrong{}:
      no.next(Within(0n, j, bs, s), t, s, {==}, e)

# Turns
# -----

def Turn.is_more(t: Fs.Turn) -> Bool:
  match t:
    case Fs.Turn.more{}:
      True{}
    case _:
      False{}

def End.is_more(e: Nt.End) -> Bool:
  match e:
    case Nt.End.more{}:
      True{}
    case _:
      False{}

# a turn that ended after n steps ends so after more
def step.next(t: Fl.Step, h: K.No(Turn.is_more(Fs.Step.turn(t)))) -> K.No(is_next(t)):
  match t:
    case Fl.Step.next{_}:
      K.ft(K.No(is_next(t)), h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def turn.stays(+n: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: K.No(Turn.is_more(Fs.Flow.turn(n, bs, f, i)))) -> {Fs.Flow.turn(Nat.add(n, k), bs, f, i) == Fs.Flow.turn(n, bs, f, i) : Fs.Turn}:
  +t1: Fl.Step = Fl.Step.next{Fs.Turn.start(f, i)}
  %run.stays(n, k, bs, t1, step.next(Fl.State.run(n, bs, t1), h)) : {Fs.Step.turn(Fl.State.run(Nat.add(n, k), bs, t1)) == Fs.Step.turn(_) : Fs.Turn}
  {==}

def after.more(+q: List<&2, Word(8n)>, e: Nt.End, h: K.No(End.is_more(Nt.End.after(q, e)))) -> K.No(End.is_more(e)):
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
      h

def turns.more(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, -n: Nat, -bs: List<&2, Fl.Block>, h: K.No(End.is_more(Fs.Flow.turns(rs, t, n, bs)))) -> K.No(Turn.is_more(t)):
  match rs t:
    case _ Fs.Turn.halt{_}:
      {==}
    case _ Fs.Turn.ask{_, _}:
      {==}
    case _ Fs.Turn.none{}:
      {==}
    case _ Fs.Turn.wrong{}:
      {==}
    case Nil{} Fs.Turn.more{}:
      h
    case Con{_, _} Fs.Turn.more{}:
      h

# the same for a run of turns
def turns.stays(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, +n: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +h: K.No(End.is_more(Fs.Flow.turns(rs, t, n, bs)))) -> {Fs.Flow.turns(rs, t, Nat.add(n, k), bs) == Fs.Flow.turns(rs, t, n, bs) : Nt.End}:
  match rs t:
    case _ Fs.Turn.halt{_}:
      {==}
    case Nil{} Fs.Turn.ask{_, _}:
      {==}
    case _ Fs.Turn.none{}:
      {==}
    case _ Fs.Turn.wrong{}:
      {==}
    case _ Fs.Turn.more{}:
      {==}
    case Con{+r, +rest} Fs.Turn.ask{+q, +f}:
      +t1 = Fs.Flow.turn(n, bs, Some{f}, r)
      +t2 = Fs.Flow.turns(rest, t1, n, bs)
      +h2 = {after.more(q, t2, h) : K.No(End.is_more(t2))}
      %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, k), bs, Some{f}, r), t1, turn.stays(n, k, bs, Some{f}, r, turns.more(rest, t1, n, bs, h2))) :
        {Nt.End.after(q, Fs.Flow.turns(rest, _, Nat.add(n, k), bs)) == Nt.End.after(q, t2) : Nt.End}
      %turns.stays(rest, t1, n, k, bs, h2) : {Nt.End.after(q, Fs.Flow.turns(rest, t1, Nat.add(n, k), bs)) == Nt.End.after(q, _) : Nt.End}
      {==}
# LAW: a run that ended with n steps for each turn ends so with more
def flow.stays(+n: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +h: K.No(End.is_more(Fs.Flow.turns(rs, Fs.Flow.turn(n, bs, f, i), n, bs)))) ->
  {Fs.Flow.turns(rs, Fs.Flow.turn(Nat.add(n, k), bs, f, i), Nat.add(n, k), bs) == Fs.Flow.turns(rs, Fs.Flow.turn(n, bs, f, i), n, bs) : Nt.End}:
  +t1 = Fs.Flow.turn(n, bs, f, i)
  %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, k), bs, f, i), t1, turn.stays(n, k, bs, f, i, turns.more(rs, t1, n, bs, h))) :
    {Fs.Flow.turns(rs, _, Nat.add(n, k), bs) == Fs.Flow.turns(rs, t1, n, bs) : Nt.End}
  turns.stays(rs, t1, n, k, bs, h)
