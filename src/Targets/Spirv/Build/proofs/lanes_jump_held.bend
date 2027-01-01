# Each frame that waits in a task waits where a block ends
# =========================================================
#
# Held of lanes_offer_real.bend, after a jump: the call d is made at the end of a block, in the state u, and all frames of d wait in u. So nothing has to be known of the frames before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_waits.bend as W
import ./lanes_tasks_gets.bend as I
import ./lanes_far.bend as Fr
import ./lanes_offer_real.bend as Of
import ./lanes_now.bend as N
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_fine.bend as Fi

# Where the block ends
# --------------------

# the task comes to the step m, where the frames ws wait
def Mid(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +m: Fl.Step, +ws: P.Fs()) -> Data:
  match own:
    case None{}:
      Hp.Ex(Nat, n => {Fl.State.run(n, bs, s) == m : Fl.Step})
    case Some{T.Own{_, +o, +gs}}:
      Gc.And(E.Up(bs, T.Beside.go(T.Offer.beside(o), gs), m, Nc.Beside.frames(T.Offer.beside(o), gs)), P.Over(ws, Nc.Beside.frames(T.Offer.beside(o), gs)))

# from the step m, above the frames ws, a block ends and makes the call d
def Ends(+bs: P.Bls(), +m: Fl.Step, +ws: P.Fs(), +d: Ss.Call) -> Data:
  Hp.Ex(Fl.State, u => Gc.And(E.Up(bs, m, Fl.Step.next{u}, ws), Gc.And(Th.Ends.in(u, d), P.Over(T.Call.frames(d), ws))))

# The frames of a call
# --------------------

# xs and the frame f on gs are both among some frames, and xs is no longer than gs
def tail.if(ks: P.Fs(), js: P.Fs(), +xs: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), +q: {P.On(ks, Con{f, gs}) == P.On(js, xs) : P.Fs()}, +h: Gc.Le(E.Len(xs), E.Len(gs))) -> P.Over(gs, xs):
  match ks js:
    case Nil{} +js0:
      E.over.drop(f, gs, xs, (js0, q), h)
    case Con{+k, +rest} Nil{}:
      E.no.longer(P.Over(gs, xs), E.Len(gs), K.le.trans(1n+E.Len(gs), E.Len(P.On(Con{k, rest}, Con{f, gs})), E.Len(gs), E.over.len(P.On(Con{k, rest}, Con{f, gs}), Con{f, gs}, (Con{k, rest}, {==})),
        (%Equal.sym(P.Fs(), P.On(Con{k, rest}, Con{f, gs}), xs, q) : Gc.Le(E.Len(_), E.Len(gs)); h)))
    case Con{+k, +rest} Con{+j, +more}:
      tail.if(rest, more, xs, f, gs, Equal.cong(P.Fs(), P.Fs(), z => Lp.rest(z), P.On(Con{k, rest}, Con{f, gs}), P.On(Con{j, more}, xs), q), h)

def tail(+all: P.Fs(), +xs: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), a: P.Over(all, Con{f, gs}), b: P.Over(all, xs), +h: Gc.Le(E.Len(xs), E.Len(gs))) -> P.Over(gs, xs):
  (+ks, p) = a
  (+js, q) = b
  tail.if(ks, js, xs, f, gs, Equal.trans(P.Fs(), P.On(ks, Con{f, gs}), all, P.On(js, xs), Equal.sym(P.Fs(), all, P.On(ks, Con{f, gs}), p), q), h)

def shift(+js: P.Fs(), +f: Fl.Frame, +rest: P.Fs(), -a: P.Fs(), +e: {a == P.On(js, Con{f, rest}) : P.Fs()}) -> {a == P.On(P.On(js, [f]), rest) : P.Fs()}:
  Equal.trans(P.Fs(), a, P.On(js, Con{f, rest}), P.On(P.On(js, [f]), rest), e, Equal.sym(P.Fs(), P.On(P.On(js, [f]), rest), P.On(js, Con{f, rest}), P.on.on(js, [f], rest)))

def held.none(xs: P.Fs(), +js: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +n: Nat, +u: Fl.State, +d: Ss.Call, +q: {Fl.State.run(n, bs, s) == Fl.Step.next{u} : Fl.Step}, +t: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}, +e: {T.Call.frames(d) == P.On(js, xs) : P.Fs()}) -> Of.Held(xs, None{}, bs, s):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (Inr{Inr{(n, (u, (d, (js, (rest, (q, (t, e)))))))}}, held.none(rest, P.On(js, [f]), bs, s, n, u, d, q, t, shift(js, f, rest, T.Call.frames(d), e)))

def one.is(+id: Nat, +o: T.Offer, +gs: P.Fs(), +f: Fl.Frame, +rest: P.Fs(), +js: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +n: Nat, +u: Fl.State, +d: Ss.Call, +q: {Fl.State.run(n, bs, T.Beside.go(T.Offer.beside(o), gs)) == Fl.Step.next{u} : Fl.Step},
  +t: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}, +a: Ss.Above(n, bs, T.Beside.go(T.Offer.beside(o), gs), Nc.Beside.frames(T.Offer.beside(o), gs)),
  +e: {T.Call.frames(d) == P.On(js, Con{f, rest}) : P.Fs()}, w: P.Over(rest, Nc.Beside.frames(T.Offer.beside(o), gs))) -> Of.At(Some{T.Own{id, o, gs}}, bs, s, f, rest):
  (+hs, +z) = w
  Inr{Inr{(n, (u, (d, (js, (hs, ((q, (t, (%z : {T.Call.frames(d) == P.On(js, Con{f, _}) : P.Fs()}; e))), a))))))}}

def one.some(+id: Nat, +o: T.Offer, +gs: P.Fs(), +f: Fl.Frame, +rest: P.Fs(), +js: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +n: Nat, +u: Fl.State, +d: Ss.Call, +q: {Fl.State.run(n, bs, T.Beside.go(T.Offer.beside(o), gs)) == Fl.Step.next{u} : Fl.Step},
  +t: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}, +a: Ss.Above(n, bs, T.Beside.go(T.Offer.beside(o), gs), Nc.Beside.frames(T.Offer.beside(o), gs)), +v: P.Over(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), gs)),
  +e: {T.Call.frames(d) == P.On(js, Con{f, rest}) : P.Fs()}, l: Gc.Alt(Gc.Le(T.Own.depth(Some{T.Own{id, o, gs}}), E.Len(rest)), Gc.Le(1n+E.Len(rest), T.Own.depth(Some{T.Own{id, o, gs}})))) -> Of.At(Some{T.Own{id, o, gs}}, bs, s, f, rest):
  match l:
    case Inl{+k}:
      one.is(id, o, gs, f, rest, js, bs, s, n, u, d, q, t, a, e, tail(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), gs), f, rest, (js, e), v, k))
    case Inr{+k}:
      Inl{k}

def held.some(xs: P.Fs(), +js: P.Fs(), +id: Nat, +o: T.Offer, +gs: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +n: Nat, +u: Fl.State, +d: Ss.Call, +q: {Fl.State.run(n, bs, T.Beside.go(T.Offer.beside(o), gs)) == Fl.Step.next{u} : Fl.Step},
  +t: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}, +a: Ss.Above(n, bs, T.Beside.go(T.Offer.beside(o), gs), Nc.Beside.frames(T.Offer.beside(o), gs)), +v: P.Over(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), gs)),
  +e: {T.Call.frames(d) == P.On(js, xs) : P.Fs()}) -> Of.Held(xs, Some{T.Own{id, o, gs}}, bs, s):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (one.some(id, o, gs, f, rest, js, bs, s, n, u, d, q, t, a, v, e, Me.le.or(T.Own.depth(Some{T.Own{id, o, gs}}), E.Len(rest))), held.some(rest, P.On(js, [f]), id, o, gs, bs, s, n, u, d, q, t, a, v, shift(js, f, rest, T.Call.frames(d), e)))

def zero.state(u: Fl.State, +bs: P.Bls(), +fs: P.Fs(), h: P.Over(B.frames.of(u), fs)) -> Ss.Above(0n, bs, Fl.Step.next{u}, fs):
  match u:
    case Fl.State{+c, +e, +gs}:
      h

def held.none.via(+bs: P.Bls(), +s: Fl.Step, +m: Fl.Step, +n: Nat, +j: Nat, +u: Fl.State, +d: Ss.Call, +q: {Fl.State.run(n, bs, s) == m : Fl.Step}, +r: {Fl.State.run(j, bs, m) == Fl.Step.next{u} : Fl.Step}, +t: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}) -> Of.Held(T.Call.frames(d), None{}, bs, s):
  held.none(T.Call.frames(d), Nil{}, bs, s, Nat.add(n, j), u, d, Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, j), bs, s), Fl.State.run(j, bs, Fl.State.run(n, bs, s)), Fl.Step.next{u}, Rf.run.add(n, j, bs, s),
    (%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), m, q) : {Fl.State.run(j, bs, _) == Fl.Step.next{u} : Fl.Step}; r)), t, {==})

def held.some.up(+id: Nat, +o: T.Offer, +gs: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +u: Fl.State, +d: Ss.Call, a: E.Up(bs, T.Beside.go(T.Offer.beside(o), gs), Fl.Step.next{u}, Nc.Beside.frames(T.Offer.beside(o), gs)), +t: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>},
  +v: P.Over(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), gs))) -> Of.Held(T.Call.frames(d), Some{T.Own{id, o, gs}}, bs, s):
  (+n, (+q, +b)) = a
  held.some(T.Call.frames(d), Nil{}, id, o, gs, bs, s, n, u, d, q, t, B.above.full(n, bs, T.Beside.go(T.Offer.beside(o), gs), Fl.Step.next{u}, Nc.Beside.frames(T.Offer.beside(o), gs), b, q,
    zero.state(u, bs, Nc.Beside.frames(T.Offer.beside(o), gs), (%B.tail.frames(u, d, t) : P.Over(_, Nc.Beside.frames(T.Offer.beside(o), gs)); v))), v, {==})

def held.tail(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +m: Fl.Step, +ws: P.Fs(), +d: Ss.Call, k: Mid(own, bs, s, m, ws), +z: Ss.Above(0n, bs, m, ws), e: Hp.Ex(Fl.State, u => Gc.And(E.Up(bs, m, Fl.Step.next{u}, ws), Gc.And({Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}, P.Over(T.Call.frames(d), ws))))) -> Of.Held(T.Call.frames(d), own, bs, s):
  match own:
    case None{}:
      (+n, +q) = k
      (+u, ((+j, (+r, _)), (+t, _))) = e
      held.none.via(bs, s, m, n, j, u, d, q, r, t)
    case Some{T.Own{+id, +o, +gs}}:
      (+a, +v) = k
      (+u, (+w, (+t, +x))) = e
      +us = Nc.Beside.frames(T.Offer.beside(o), gs)
      held.some.up(id, o, gs, bs, s, u, d, E.up.of(bs, T.Beside.go(T.Offer.beside(o), gs), Fl.Step.next{u}, us, E.self.on(bs, T.Beside.go(T.Offer.beside(o), gs), m, Fl.Step.next{u}, us, E.up.to(bs, T.Beside.go(T.Offer.beside(o), gs), m, us, a), E.zero.down(bs, m, ws, us, z, v),
        E.up.down(bs, m, Fl.Step.next{u}, ws, us, w, v))), t, E.over.trans(T.Call.frames(d), ws, us, x, v))

def held.in(+own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +m: Fl.Step, +ws: P.Fs(), +d: Ss.Call, k: Mid(own, bs, s, m, ws), +z: Ss.Above(0n, bs, m, ws), +u: Fl.State, +w: E.Up(bs, m, Fl.Step.next{u}, ws), +x: P.Over(T.Call.frames(d), ws),
  h: Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(u) == Some{e} : Maybe<&2, Ss.Call>}, {T.Call.frames(e) == T.Call.frames(d) : P.Fs()}))) -> Of.Held(T.Call.frames(d), own, bs, s):
  (+e, (+t, +q)) = h
  %q : Of.Held(_, own, bs, s)
  held.tail(own, bs, s, m, ws, e, k, z, (u, (w, (t, (%Equal.sym(P.Fs(), T.Call.frames(e), T.Call.frames(d), q) : P.Over(_, ws); x)))))

# THE LEMMA OF THIS FILE
def held(+own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +m: Fl.Step, +ws: P.Fs(), +d: Ss.Call, k: Mid(own, bs, s, m, ws), +z: Ss.Above(0n, bs, m, ws), h: Ends(bs, m, ws, d)) -> Of.Held(T.Call.frames(d), own, bs, s):
  (+u, (+w, (+n, +x))) = h
  held.in(own, bs, s, m, ws, d, k, z, u, w, x, B.in.tail(u, d, n))

# A call goes on
# --------------

def mid.some(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +l: P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)),
  e: Either<{T.Point.call{c} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs))>) ->
  Gc.And(E.Up(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))):
  match e:
    case Inl{+q}:
      Bl.first.not(o, Gc.And(E.Up(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))), c, fs, bs, l, Fi.call.eq(c, T.Offer.enter(o, fs), q))
    case Inr{Tuple{a, _}}:
      (E.up.of(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), a), l)

def mid.in(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, k: G.OwnIn(bs, o, fs, T.Point.call{c}), +l: P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))) ->
  Gc.And(E.Up(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))):
  (_, e) = k
  mid.some(bs, o, fs, c, l, e)

def mid.task(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, k: Either<Bl.Bare(bs, o, fs, T.Point.call{c}), G.OwnIn(bs, o, fs, T.Point.call{c})>, +l: P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))) ->
  Gc.And(E.Up(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))):
  mid.in(bs, o, fs, c, Bl.works(bs, o, fs, T.Point.call{c}, +q => Bl.rest.not(bs, o, fs, c, l, q), k), l)

def mid.call(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, k: T.Task.comes(bs, s, own, T.Point.call{c}), l: Fr.Own.on(bs, own, c)) -> Mid(own, bs, s, Ss.Call.step(bs, c), S.Call.rest(bs, c)):
  match own:
    case None{}:
      (+n, q) = k
      (n, q)
    case Some{T.Own{_, +o, +fs}}:
      mid.task(bs, o, fs, c, k, B.on.over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), l))

def far.ends(+bs: P.Bls(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d)) -> Ends(bs, Ss.Call.step(bs, c), S.Call.rest(bs, c), d):
  (+p, (_, +t)) = h
  +o = E.over.refl(S.Call.rest(bs, c))
  +z = {Fr.far.zero(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, o) : Ss.Above(0n, bs, Ss.Call.step(bs, c), S.Call.rest(bs, c))}
  (u, ((i, (B.path.run(i, bs, Ss.Call.step(bs, c), u, p), W.above.less(i, bs, Ss.Call.step(bs, c), S.Call.rest(bs, c), B.path.down(Ss.Call.step(bs, c), i, bs, u, S.Call.rest(bs, c), p, z)))),
    (t, Fr.far.frames(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, o))))

# the last entry waits at more frames than there were before
def deep.more(es: J.Entries(), +n: Nat, +js: P.Fs(), h: Fi.Nest(es, n, js)) -> Gc.Le(n, J.Entries.deep(es, n)):
  match es:
    case Nil{}:
      K.le.refl(n)
    case Con{+x, +rest}:
      (+a, (_, c)) = h
      K.le.trans(n, T.Entry.depth(x), J.Entries.deep(rest, T.Entry.depth(x)), K.le.trans(n, E.Len(T.Entry.under(x)), T.Entry.depth(x), a, E.le.pred(E.Len(T.Entry.under(x)), T.Entry.depth(x), E.under.depth(x))), deep.more(rest, T.Entry.depth(x), js, c))

def runs.with(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(), a: T.Task.comes(bs, s, own, T.Point.call{c}) & Fi.Owned(own, T.Point.call{c}),
  n: Gc.And(Fi.Nest(es, T.Own.depth(own), T.Call.frames(c)), Fi.Nest(more, J.Entries.deep(es, T.Own.depth(own)), T.Call.frames(c))), +t: Fi.Sits(T.Call.frames(c), S.Call.rest(bs, c)), +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), p: J.Runs.past(bs, own, c, es, more)) -> Of.Held(T.Call.frames(d), own, bs, s):
  (a0, +o) = a
  (+n1, n2) = n
  +m = {Fi.past.len(own, bs, c, es, more, t, o, n1, n2, p) : Gc.Le(J.Entries.deep(es, T.Own.depth(own)), E.Len(S.Call.rest(bs, c)))}
  +l = {K.le.trans(T.Own.depth(own), J.Entries.deep(es, T.Own.depth(own)), E.Len(S.Call.rest(bs, c)), deep.more(es, T.Own.depth(own), T.Call.frames(c), n1), m) : Gc.Le(T.Own.depth(own), E.Len(S.Call.rest(bs, c)))}
  held(own, bs, s, Ss.Call.step(bs, c), S.Call.rest(bs, c), d, mid.call(own, bs, s, c, a0, Fi.own.on(own, bs, c, t, l, o)), Fr.far.zero(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c))), far.ends(bs, i, u, c, d, h))

# a call goes on by Flow
def runs(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(), a: T.Task.comes(bs, s, own, T.Point.call{c}), n: Fi.Nest(List.append(&2, T.Entry, es, more), T.Own.depth(own), T.Call.frames(c)),
  +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), p: J.Runs.past(bs, own, c, es, more)) -> Of.Held(T.Call.frames(d), own, bs, s):
  runs.with(bs, s, own, c, d, i, u, es, more, Fi.owned(own, bs, s, T.Point.call{c}, a), Fi.nest.first(es, more, T.Own.depth(own), T.Call.frames(c), n), Fi.sit(c, bs, Fi.far.next(bs, i, u, Ss.Call.step(bs, c), d, h)), h, p)

# The call beside
# ---------------

# the block of the call beside r on the frames fs ends in a state that makes the call d
def jumps.makes(+bs: P.Bls(), +r: Nc.Beside, +fs: P.Fs(), +u: Fl.State, +d: Ss.Call, h: G.Jumps(bs, u, T.Beside.go(r, fs), d)) -> N.Makes(bs, r, fs, d):
  (+j, +g) = h
  (+a, (+t, _)) = g
  +us = Nc.Beside.frames(r, fs)
  (G.jump.up(bs, j, u, T.Beside.go(r, fs), d, us, g, G.go.over(r, fs)), (G.jump.frames(bs, j, u, T.Beside.go(r, fs), d, us, g, G.go.over(r, fs)),
    (u, (W.goes.up(j, bs, T.Beside.go(r, fs), u, us, a, I.go.zero(bs, r, fs)), B.in.tail(u, d, t)))))

def held.makes(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs(), +d: Ss.Call, k: Mid(own, bs, s, T.Beside.go(r, fs), Nc.Beside.frames(r, fs)), h: N.Makes(bs, r, fs, d)) -> Of.Held(T.Call.frames(d), own, bs, s):
  (_, (v, (+u, (+a, +t)))) = h
  held.in(own, bs, s, T.Beside.go(r, fs), Nc.Beside.frames(r, fs), d, k, I.go.zero(bs, r, fs), u, a, v, t)

def mid.mine(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs(), k: I.Mine(own, bs, s, r, fs)) -> Mid(own, bs, s, T.Beside.go(r, fs), Nc.Beside.frames(r, fs)):
  match own:
    case None{}:
      k
    case Some{T.Own{_, +o, +gs}}:
      (_, (a, v)) = k
      (a, E.over.trans(Nc.Beside.frames(r, fs), fs, Nc.Beside.frames(T.Offer.beside(o), gs), G.beside.over(r, fs), v))

# a task that comes to a call beside, and makes its call d
def makes(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +d: Ss.Call, k: T.Task.comes(bs, s, own, T.Point.waits{id, o, r, fs}), m: N.Makes(bs, r, fs, d)) -> Of.Held(T.Call.frames(d), own, bs, s):
  held.makes(own, bs, s, r, fs, d, mid.mine(own, bs, s, r, fs, I.mine.of(own, bs, s, id, o, r, fs, k)), m)

# the own work comes to its call beside
def enters(+bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: P.Fs(), +d: Ss.Call, m: N.Makes(bs, T.Offer.beside(o), fs, d)) -> Of.Held(T.Call.frames(d), Some{T.Own{id, o, fs}}, bs, s):
  +go = T.Beside.go(T.Offer.beside(o), fs)
  +us = Nc.Beside.frames(T.Offer.beside(o), fs)
  +z = {I.go.zero(bs, T.Offer.beside(o), fs) : Ss.Above(0n, bs, go, us)}
  held.makes(Some{T.Own{id, o, fs}}, bs, s, T.Offer.beside(o), fs, d, ((0n, ({==}, z)), E.over.refl(us)), m)
