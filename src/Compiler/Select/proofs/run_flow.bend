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

# Steps
# -----

def is_next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

def is_wrong(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

# a step that goes on for ever is where it was
def run.end(n: Nat, -bs: List<&2, Fl.Block>, t: Fl.Step, h: {is_next(t) == False{} : Bool}) -> {Fl.State.run(n, bs, t) == t : Fl.Step}:
  match n t:
    case 0n Fl.Step.next{_}:
      {==}
    case 1n+(+m) Fl.Step.next{+s}:
      K.ft({Fl.State.run(1n+m, bs, Fl.Step.next{s}) == Fl.Step.next{s} : Fl.Step}, h)
    case 0n Fl.Step.done{_}:
      {==}
    case 1n+_ Fl.Step.done{_}:
      {==}
    case 0n Fl.Step.stuck{}:
      {==}
    case 1n+_ Fl.Step.stuck{}:
      {==}
    case 0n Fl.Step.wrong{}:
      {==}
    case 1n+_ Fl.Step.wrong{}:
      {==}

def run.add(i: Nat, +m: Nat, +bs: List<&2, Fl.Block>, t: Fl.Step) -> {Fl.State.run(Nat.add(i, m), bs, t) == Fl.State.run(m, bs, Fl.State.run(i, bs, t)) : Fl.Step}:
  match i t:
    case 0n Fl.Step.next{_}:
      {==}
    case 0n Fl.Step.done{_}:
      {==}
    case 0n Fl.Step.stuck{}:
      {==}
    case 0n Fl.Step.wrong{}:
      {==}
    case 1n+j Fl.Step.next{s}:
      run.add(j, m, bs, Fl.State.step(bs, s))
    case 1n+_ Fl.Step.done{+v}:
      Equal.sym(Fl.Step, Fl.State.run(m, bs, Fl.Step.done{v}), Fl.Step.done{v}, run.end(m, bs, Fl.Step.done{v}, {==}))
    case 1n+_ Fl.Step.stuck{}:
      Equal.sym(Fl.Step, Fl.State.run(m, bs, Fl.Step.stuck{}), Fl.Step.stuck{}, run.end(m, bs, Fl.Step.stuck{}, {==}))
    case 1n+_ Fl.Step.wrong{}:
      Equal.sym(Fl.Step, Fl.State.run(m, bs, Fl.Step.wrong{}), Fl.Step.wrong{}, run.end(m, bs, Fl.Step.wrong{}, {==}))

# a run that ended after m steps ends so after more
def run.stays(+m: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, h: {is_next(Fl.State.run(m, bs, t)) == False{} : Bool}) -> {Fl.State.run(Nat.add(m, k), bs, t) == Fl.State.run(m, bs, t) : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(m, k), bs, t), Fl.State.run(k, bs, Fl.State.run(m, bs, t)), Fl.State.run(m, bs, t), run.add(m, k, bs, t), run.end(k, bs, Fl.State.run(m, bs, t), h))

def run.same(+i: Nat, +j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, h: {is_next(Fl.State.run(i, bs, t)) == False{} : Bool}, g: {is_next(Fl.State.run(j, bs, t)) == False{} : Bool}) -> {Fl.State.run(i, bs, t) == Fl.State.run(j, bs, t) : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(i, bs, t), Fl.State.run(Nat.add(i, j), bs, t), Fl.State.run(j, bs, t), Equal.sym(Fl.Step, Fl.State.run(Nat.add(i, j), bs, t), Fl.State.run(i, bs, t), run.stays(i, j, bs, t, h)),
    (%K.add.comm(j, i) : {Fl.State.run(_, bs, t) == Fl.State.run(j, bs, t) : Fl.Step}; run.stays(j, i, bs, t, g)))

# from a state s on the way, whose next step is u
def run.on(+i: Nat, +j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(bs, s) == u : Fl.Step}) -> {Fl.State.run(Nat.add(i, 1n+j), bs, t) == Fl.State.run(j, bs, u) : Fl.Step}:
  %g : {Fl.State.run(Nat.add(i, 1n+j), bs, t) == Fl.State.run(j, bs, _) : Fl.Step}
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, 1n+j), bs, t), Fl.State.run(1n+j, bs, Fl.State.run(i, bs, t)), Fl.State.run(j, bs, Fl.State.step(bs, s)), run.add(i, 1n+j, bs, t),
    (%Equal.sym(Fl.Step, Fl.State.run(i, bs, t), Fl.Step.next{s}, e) : {Fl.State.run(1n+j, bs, _) == Fl.State.run(j, bs, Fl.State.step(bs, s)) : Fl.Step}; {==}))

def no.next(-g: Type, +t: Fl.Step, +s: Fl.State, h: {is_next(t) == False{} : Bool}, e: {t == Fl.Step.next{s} : Fl.Step}) -> g:
  K.ft(g, (%e : {is_next(_) == False{} : Bool}; h))

# a run that ended after m steps passed the state s before, whose next step is u: j steps
# are left
def Left(+m: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +u: Fl.Step) -> Data:
  Hp.Ex(Nat, j => Gc.And({m == Nat.add(i, 1n+j) : Nat}, {Fl.State.run(j, bs, u) == Fl.State.run(m, bs, t) : Fl.Step}))

def left.at(+j: Nat, +m: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(bs, s) == u : Fl.Step}, +q: {m == Nat.add(i, 1n+j) : Nat}) -> Left(m, i, bs, t, u):
  (j, (q, (%Equal.sym(Nat, m, Nat.add(i, 1n+j), q) : {Fl.State.run(j, bs, u) == Fl.State.run(_, bs, t) : Fl.Step}; Equal.sym(Fl.Step, Fl.State.run(Nat.add(i, 1n+j), bs, t), Fl.State.run(j, bs, u), run.on(i, j, bs, t, s, u, e, g)))))

def left.or(+m: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, +e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(bs, s) == u : Fl.Step}, +over: {is_next(Fl.State.run(m, bs, t)) == False{} : Bool}, o: Gc.Alt(Gc.Le(1n+i, m), Gc.Le(1n+m, 1n+i))) -> Left(m, i, bs, t, u):
  match o:
    case Inl{+le}:
      left.at(Nat.sub(m, 1n+i), m, i, bs, t, s, u, e, g, Equal.trans(Nat, m, 1n+Nat.add(i, Nat.sub(m, 1n+i)), Nat.add(i, 1n+Nat.sub(m, 1n+i)),
        Equal.sym(Nat, Nat.add(1n+i, Nat.sub(m, 1n+i)), m, K.le.sub(1n+i, m, le)), Equal.sym(Nat, Nat.add(i, 1n+Nat.sub(m, 1n+i)), 1n+Nat.add(i, Nat.sub(m, 1n+i)), K.add.succ(i, Nat.sub(m, 1n+i)))))
    case Inr{+le}:
      no.next(Left(m, i, bs, t, u), Fl.State.run(i, bs, t), s, (%K.le.sub(m, i, le) : {is_next(Fl.State.run(_, bs, t)) == False{} : Bool};
        %Equal.sym(Fl.Step, Fl.State.run(Nat.add(m, Nat.sub(i, m)), bs, t), Fl.State.run(m, bs, t), run.stays(m, Nat.sub(i, m), bs, t, over)) : {is_next(_) == False{} : Bool}; over), e)

def left(+m: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, +e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(bs, s) == u : Fl.Step}, +over: {is_next(Fl.State.run(m, bs, t)) == False{} : Bool}) -> Left(m, i, bs, t, u):
  left.or(m, i, bs, t, s, u, e, g, over, M.le.or(1n+i, m))

# Words
# -----

def max.l(a: Nat, b: Nat) -> Gc.Le(a, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+(+p) 0n:
      K.le.refl(1n+p)
    case 1n+p 1n+q:
      max.l(p, q)

def max.r(a: Nat, b: Nat) -> Gc.Le(b, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      K.le.refl(b0)
    case 1n+(+p) 0n:
      {==}
    case 1n+p 1n+q:
      max.r(p, q)

# the words of a state on the way, and of the rest of the run, are among those of the run
def Within(+w: Nat, +j: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State) -> Data:
  Gc.And(Gc.Le(Fs.State.words(s), w), Gc.Le(Fs.Run.words(j, bs, Fl.State.step(bs, s)), w))

def within.up(+j: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, +a: Nat, +w: Nat, h: Within(w, j, bs, s)) -> Within(Nat.max(a, w), j, bs, s):
  (l, g) = h
  (K.le.trans(Fs.State.words(s), w, Nat.max(a, w), l, max.r(a, w)), K.le.trans(Fs.Run.words(j, bs, Fl.State.step(bs, s)), w, Nat.max(a, w), g, max.r(a, w)))

def within(i: Nat, +j: Nat, +bs: List<&2, Fl.Block>, t: Fl.Step, +s: Fl.State, e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}) -> Within(Fs.Run.words(Nat.add(i, 1n+j), bs, t), j, bs, s):
  match i t:
    case 0n +t0:
      %Equal.sym(Fl.Step, t0, Fl.Step.next{s}, e) : Within(Fs.Run.words(1n+j, bs, _), j, bs, s)
      (max.l(Fs.State.words(s), Fs.Run.words(j, bs, Fl.State.step(bs, s))), max.r(Fs.State.words(s), Fs.Run.words(j, bs, Fl.State.step(bs, s))))
    case 1n+(+p) Fl.Step.next{+t0}:
      within.up(j, bs, s, Fs.State.words(t0), Fs.Run.words(Nat.add(p, 1n+j), bs, Fl.State.step(bs, t0)), within(p, j, bs, Fl.State.step(bs, t0), s, e))
    case 1n+(+p) Fl.Step.done{+v}:
      no.next(Within(0n, j, bs, s), Fl.Step.done{v}, s, {==}, e)
    case 1n+(+p) Fl.Step.stuck{}:
      no.next(Within(0n, j, bs, s), Fl.Step.stuck{}, s, {==}, e)
    case 1n+(+p) Fl.Step.wrong{}:
      no.next(Within(0n, j, bs, s), Fl.Step.wrong{}, s, {==}, e)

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
def step.next(t: Fl.Step, h: {Turn.is_more(Fs.Step.turn(t)) == False{} : Bool}) -> {is_next(t) == False{} : Bool}:
  match t:
    case Fl.Step.next{+s}:
      K.ft({is_next(Fl.Step.next{s}) == False{} : Bool}, h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def turn.stays(+n: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: {Turn.is_more(Fs.Flow.turn(n, bs, f, i)) == False{} : Bool}) -> {Fs.Flow.turn(Nat.add(n, k), bs, f, i) == Fs.Flow.turn(n, bs, f, i) : Fs.Turn}:
  Equal.cong(Fl.Step, Fs.Turn, t => Fs.Step.turn(t), Fl.State.run(Nat.add(n, k), bs, Fl.Step.next{Fs.Turn.start(f, i)}), Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(f, i)}),
    run.stays(n, k, bs, Fl.Step.next{Fs.Turn.start(f, i)}, step.next(Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(f, i)}), h)))

def after.more(+q: List<&2, Word(8n)>, e: Nt.End, h: {End.is_more(Nt.End.after(q, e)) == False{} : Bool}) -> {End.is_more(e) == False{} : Bool}:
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

def turns.more(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, -n: Nat, -bs: List<&2, Fl.Block>, h: {End.is_more(Fs.Flow.turns(rs, t, n, bs)) == False{} : Bool}) -> {Turn.is_more(t) == False{} : Bool}:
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
def turns.stays(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, +n: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +h: {End.is_more(Fs.Flow.turns(rs, t, n, bs)) == False{} : Bool}) -> {Fs.Flow.turns(rs, t, Nat.add(n, k), bs) == Fs.Flow.turns(rs, t, n, bs) : Nt.End}:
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
    case Con{+r, +rest} Fs.Turn.ask{+q, +f}:
      +h2 = {after.more(q, Fs.Flow.turns(rest, Fs.Flow.turn(n, bs, Some{f}, r), n, bs), h) : {End.is_more(Fs.Flow.turns(rest, Fs.Flow.turn(n, bs, Some{f}, r), n, bs)) == False{} : Bool}}
      %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, k), bs, Some{f}, r), Fs.Flow.turn(n, bs, Some{f}, r), turn.stays(n, k, bs, Some{f}, r, turns.more(rest, Fs.Flow.turn(n, bs, Some{f}, r), n, bs, h2))) :
        {Nt.End.after(q, Fs.Flow.turns(rest, _, Nat.add(n, k), bs)) == Nt.End.after(q, Fs.Flow.turns(rest, Fs.Flow.turn(n, bs, Some{f}, r), n, bs)) : Nt.End}
      Equal.cong(Nt.End, Nt.End, e => Nt.End.after(q, e), Fs.Flow.turns(rest, Fs.Flow.turn(n, bs, Some{f}, r), Nat.add(n, k), bs), Fs.Flow.turns(rest, Fs.Flow.turn(n, bs, Some{f}, r), n, bs), turns.stays(rest, Fs.Flow.turn(n, bs, Some{f}, r), n, k, bs, h2))
    case Con{_, _} Fs.Turn.none{}:
      {==}
    case Con{_, _} Fs.Turn.wrong{}:
      {==}
    case Con{_, _} Fs.Turn.more{}:
      {==}

# LAW: a run that ended with n steps for each turn ends so with more
def flow.stays(+n: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +h: {End.is_more(Fs.Flow.turns(rs, Fs.Flow.turn(n, bs, f, i), n, bs)) == False{} : Bool}) ->
  {Fs.Flow.turns(rs, Fs.Flow.turn(Nat.add(n, k), bs, f, i), Nat.add(n, k), bs) == Fs.Flow.turns(rs, Fs.Flow.turn(n, bs, f, i), n, bs) : Nt.End}:
  %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, k), bs, f, i), Fs.Flow.turn(n, bs, f, i), turn.stays(n, k, bs, f, i, turns.more(rs, Fs.Flow.turn(n, bs, f, i), n, bs, h))) :
    {Fs.Flow.turns(rs, _, Nat.add(n, k), bs) == Fs.Flow.turns(rs, Fs.Flow.turn(n, bs, f, i), n, bs) : Nt.End}
  turns.stays(rs, Fs.Flow.turn(n, bs, f, i), n, k, bs, h)
