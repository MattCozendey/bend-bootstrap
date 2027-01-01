# A value that comes late: the first lane runs the call beside of an offer itself, and goes on after it
# =====================================================================================================
#
# The task is somewhere in this call. The value is that of the call, so the call would come to it from here too: both ways start where the call does, and the call gives
# its value only once.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/divide.bend as D
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_waits.bend as H
import ./lanes_tasks_gets.bend as I
import ./lanes_tasks_said.bend as Sd
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_fine.bend as Fi
import ./lanes_there_gives.bend as Gv

# Two ways from one step
# ----------------------

# the way after i steps leaves the frames alone too
def above.at(i: Nat, +j: Nat, +bs: P.Bls(), s: Fl.Step, +fs: P.Fs(), h: Ss.Above(Nat.add(i, j), bs, s, fs)) -> Ss.Above(j, bs, Fl.State.run(i, bs, s), fs):
  match i s:
    case 0n Fl.Step.next{+t}:
      h
    case 0n Fl.Step.done{+v}:
      h
    case 0n Fl.Step.stuck{}:
      h
    case 0n Fl.Step.wrong{}:
      h
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (_, r) = h
      above.at(m, j, bs, Fl.State.step(bs, Fl.State{c, e, gs}), fs, r)
    case 1n+(+m) Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(j, bs, Fl.Step.done{v}, fs), h)
    case 1n+(+m) Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(j, bs, Fl.Step.stuck{}, fs), h)
    case 1n+(+m) Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(j, bs, Fl.Step.wrong{}, fs), h)

def above.first(j: Nat, +bs: P.Bls(), s: Fl.Step, +fs: P.Fs(), h: Ss.Above(j, bs, s, fs)) -> Ss.Above(0n, bs, s, fs):
  match j s:
    case 0n +t:
      h
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (a, _) = h
      a
    case 1n+(+m) Fl.Step.done{+v}:
      h
    case 1n+(+m) Fl.Step.stuck{}:
      h
    case 1n+(+m) Fl.Step.wrong{}:
      h

# the step that takes the frame g has not g any more
def taken.not(-X: Type, +bs: P.Bls(), +s: Fl.Step, +g: Fl.Frame, +ks: P.Fs(), +d: Fl.Code, +e: Fl.Val, q: {s == Fl.Step.next{Fl.State{d, e, ks}} : Fl.Step}, h: Ss.Above(0n, bs, s, Con{g, ks})) -> X:
  E.no.longer(X, E.Len(ks), E.over.len(ks, Con{g, ks}, (%q : Ss.Above(0n, bs, _, Con{g, ks}); h)))

def late.le(n: Nat, +m: Nat, h: {Nat.is_le(n, m) == False{} : Bool}) -> Gc.Le(m, Nat.sub(n, 1n)):
  match n:
    case 0n:
      K.ft(Gc.Le(m, 0n), (%K.le.of_zero(m) : {_ == False{} : Bool}; h))
    case 1n+(+c):
      %Equal.sym(Nat, Nat.sub(c, 0n), c, K.sub.zero(c)) : Gc.Le(m, _)
      D.le.less(c, m, h)

# the call gave its value not before the task was at the step c
def after.if(b: Bool, +n: Nat, +m: Nat, +e: {Nat.is_le(n, m) == b : Bool}, +bs: P.Bls(), +s: Fl.Step, +g: Fl.Frame, +ks: P.Fs(), +d: Fl.Code, +v: Fl.Val, +a: Ss.Above(Nat.sub(n, 1n), bs, s, Con{g, ks}), +q: {Fl.State.run(m, bs, s) == Fl.Step.next{Fl.State{d, v, ks}} : Fl.Step}) -> Gc.Le(n, m):
  match b:
    case True{}:
      e
    case False{}:
      +l = {late.le(n, m, e) : Gc.Le(m, Nat.sub(n, 1n))}
      taken.not(Gc.Le(n, m), bs, Fl.State.run(m, bs, s), g, ks, d, v, q, above.first(Nat.sub(Nat.sub(n, 1n), m), bs, Fl.State.run(m, bs, s), Con{g, ks},
        above.at(m, Nat.sub(Nat.sub(n, 1n), m), bs, s, Con{g, ks}, (%Equal.sym(Nat, Nat.add(m, Nat.sub(Nat.sub(n, 1n), m)), Nat.sub(n, 1n), K.le.sub(m, Nat.sub(n, 1n), l)) : Ss.Above(_, bs, s, Con{g, ks}); a))))

# so the way goes on from c to the value, and leaves the frames fs alone
def way.rest(+n: Nat, +m: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, +fs: P.Fs(), +l: Gc.Le(n, m), +q1: {Fl.State.run(n, bs, s) == t : Fl.Step}, +q2: {Fl.State.run(m, bs, s) == u : Fl.Step}, +a: Ss.Above(m, bs, s, fs)) ->
  Gc.And(Ss.Above(0n, bs, t, fs), E.Up(bs, t, u, fs)):
  +e = {K.le.sub(n, m, l) : {Nat.add(n, Nat.sub(m, n)) == m : Nat}}
  +b = {(%q1 : Ss.Above(Nat.sub(m, n), bs, _, fs); above.at(n, Nat.sub(m, n), bs, s, fs, (%Equal.sym(Nat, Nat.add(n, Nat.sub(m, n)), m, e) : Ss.Above(_, bs, s, fs); a))) : Ss.Above(Nat.sub(m, n), bs, t, fs)}
  (above.first(Nat.sub(m, n), bs, t, fs, b), (Nat.sub(m, n), ((%q1 : {Fl.State.run(Nat.sub(m, n), bs, _) == u : Fl.Step};
    Equal.trans(Fl.Step, Fl.State.run(Nat.sub(m, n), bs, Fl.State.run(n, bs, s)), Fl.State.run(Nat.add(n, Nat.sub(m, n)), bs, s), u, Equal.sym(Fl.Step, Fl.State.run(Nat.add(n, Nat.sub(m, n)), bs, s), Fl.State.run(Nat.sub(m, n), bs, Fl.State.run(n, bs, s)), Rf.run.add(n, Nat.sub(m, n), bs, s)),
      (%Equal.sym(Nat, Nat.add(n, Nat.sub(m, n)), m, e) : {Fl.State.run(_, bs, s) == u : Fl.Step}; q2))), H.above.less(Nat.sub(m, n), bs, t, fs, b))))

def Rest(+bs: P.Bls(), +t: Fl.Step, +r: Nc.Beside, +y: Fl.Val, +fs: P.Fs()) -> Data:
  Gc.And(Ss.Above(0n, bs, t, fs), E.Up(bs, t, Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), fs))

def rest.of(r: Nc.Beside, +bs: P.Bls(), +t: Fl.Step, +y: Fl.Val, +fs: P.Fs(), +d: Fl.Code, +k: I.Takes(bs, y, I.frame(r), d), h1: E.Up(bs, T.Beside.go(r, fs), t, Nc.Beside.frames(r, fs)), h2: E.Up(bs, T.Beside.go(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), fs)) -> Rest(bs, t, r, y, fs):
  match r:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      (+n, (+q1, +a1)) = h1
      (+m, (+q2, +a2)) = h2
      +s = T.Beside.go(Nc.Beside{c, e, hs, g, gs, js}, fs)
      +w = {I.takes.all(bs, y, g, d, P.On(js, fs), k) : {Fl.Step.ret(bs, y, Con{g, P.On(js, fs)}) == Fl.Step.next{Fl.State{d, Fl.Val.con{y, I.env(g)}, P.On(js, fs)}} : Fl.Step}}
      way.rest(n, m, bs, s, t, Fl.Step.ret(bs, y, Con{g, P.On(js, fs)}), fs, after.if(Nat.is_le(n, m), n, m, {==}, bs, s, g, P.On(js, fs), d, Fl.Val.con{y, I.env(g)}, a1, Equal.trans(Fl.Step, Fl.State.run(m, bs, s), Fl.Step.ret(bs, y, Con{g, P.On(js, fs)}), Fl.Step.next{Fl.State{d, Fl.Val.con{y, I.env(g)}, P.On(js, fs)}}, q2, w)),
        q1, q2, B.above.full(m, bs, s, Fl.Step.ret(bs, y, Con{g, P.On(js, fs)}), fs, a2, q2, (%Equal.sym(Fl.Step, Fl.Step.ret(bs, y, Con{g, P.On(js, fs)}), Fl.Step.next{Fl.State{d, Fl.Val.con{y, I.env(g)}, P.On(js, fs)}}, w) : Ss.Above(0n, bs, _, fs); (js, {==}))))

# The entries before this one
# ---------------------------

# the shorter one of two ends of js is an end of the other one
def end.if(ks: P.Fs(), hs: P.Fs(), +ws: P.Fs(), +xs: P.Fs(), +q: {P.On(ks, ws) == P.On(hs, xs) : P.Fs()}, +l: Gc.Le(E.Len(xs), E.Len(ws))) -> P.Over(ws, xs):
  match ks hs:
    case Nil{} +hs0:
      (hs0, q)
    case Con{+k, +rest} Nil{}:
      E.no.longer(P.Over(ws, xs), E.Len(ws), K.le.trans(1n+E.Len(ws), E.Len(P.On(Con{k, rest}, ws)), E.Len(ws), E.over.len(P.On(rest, ws), ws, (rest, {==})), (%Equal.sym(P.Fs(), P.On(Con{k, rest}, ws), xs, q) : Gc.Le(E.Len(_), E.Len(ws)); l)))
    case Con{+k, +rest} Con{+h, +more}:
      end.if(rest, more, ws, xs, Equal.cong(P.Fs(), P.Fs(), z => Lp.rest(z), P.On(Con{k, rest}, ws), P.On(Con{h, more}, xs), q), l)

def end(+js: P.Fs(), +ws: P.Fs(), +xs: P.Fs(), a: P.Over(js, ws), b: P.Over(js, xs), +l: Gc.Le(E.Len(xs), E.Len(ws))) -> P.Over(ws, xs):
  (+ks, p) = a
  (+hs, q) = b
  end.if(ks, hs, ws, xs, Equal.trans(P.Fs(), P.On(ks, ws), js, P.On(hs, xs), Equal.sym(P.Fs(), js, P.On(ks, ws), p), q), l)

def low.con(+x: T.Entry, +rest: J.Entries(), +n: Nat, +js: P.Fs(), +ws: P.Fs(), +t: P.Over(js, ws), +a: Gc.Le(n, E.Len(T.Entry.under(x))), +b: E.Entry.is_low(js, x), ih: Fi.LowIn(rest, T.Entry.depth(x), ws)) -> Fi.LowIn(Con{x, rest}, n, ws):
  (+c, d) = ih
  (K.le.trans(n, E.Len(T.Entry.under(x)), E.Len(ws), a, K.le.trans(E.Len(T.Entry.under(x)), T.Entry.depth(x), E.Len(ws), E.le.pred(E.Len(T.Entry.under(x)), T.Entry.depth(x), E.under.depth(x)), c)),
    (E.low.to(x, ws, end(js, ws, E.Entry.held(x), t, b, (%Equal.sym(Nat, E.Len(E.Entry.held(x)), T.Entry.depth(x), E.held.len(x)) : Gc.Le(_, E.Len(ws)); c))), d))

def low(es: J.Entries(), +n: Nat, +js: P.Fs(), +ws: P.Fs(), +t: P.Over(js, ws), +l: Gc.Le(J.Entries.deep(es, n), E.Len(ws)), h: Fi.Nest(es, n, js)) -> Fi.LowIn(es, n, ws):
  match es:
    case Nil{}:
      (l, Unit{})
    case Con{+x, +rest}:
      (a, (b, c)) = h
      low.con(x, rest, n, js, ws, t, a, b, low(rest, T.Entry.depth(x), js, ws, t, l, c))

# the entries before e, and e
def Parted(+es: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry) -> Type:
  T.Entries.fine(es, bs, s, p, n) & T.Entry.fine(bs, s, p, e)

def parted.con(+x: T.Entry, +rest: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, a: Gc.Le(n, E.Len(T.Entry.under(x))), b: T.Entry.fine(bs, s, p, x), ih: Parted(rest, T.Entry.depth(x), bs, s, p, e)) -> Parted(Con{x, rest}, n, bs, s, p, e):
  (c, d) = ih
  ((a, (b, c)), d)

def parted(es: J.Entries(), +more: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, h: T.Entries.fine(List.append(&2, T.Entry, es, Con{e, more}), bs, s, p, n)) -> Parted(es, n, bs, s, p, e):
  match es:
    case Nil{}:
      (_, (b, _)) = h
      (Unit{}, b)
    case Con{+x, +rest}:
      (a, (b, c)) = h
      parted.con(x, rest, n, bs, s, p, e, a, b, parted(rest, more, T.Entry.depth(x), bs, s, p, e, c))

# THE VALUE IS THERE
# ------------------

def Went(+bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs(), +y: Fl.Val, +es: J.Entries()) -> Type:
  T.Task.fine(bs, s, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es})

def went.rest(+bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +r: Nc.Beside, +fs: P.Fs(), +y: Fl.Val, +es: J.Entries(), m: T.Comes(bs, s, T.Beside.go(r, fs)), w: E.Up(bs, T.Beside.go(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), fs),
  +g: {Ss.Call.is_good(Ss.Give.call(y, Nc.Beside.frames(r, fs))) == True{} : Bool}, e: T.Entries.fine(es, bs, s, T.Point.call{c}, 0n), l: Fi.LowIn(es, 0n, fs), z: Rest(bs, Ss.Call.step(bs, c), r, y, fs)) -> Went(bs, s, r, fs, y, es):
  (_, l1) = l
  (+z0, +z1) = z
  +q = {Equal.sym(Fl.Step, Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs))), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), C.give.step(bs, y, Nc.Beside.frames(r, fs))) : {Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)) == Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs))) : Fl.Step}}
  (Cc.chain(bs, s, T.Beside.go(r, fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs))), m, (%q : T.Comes(bs, T.Beside.go(r, fs), _); G.up.comes(bs, T.Beside.go(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), fs, w))),
    (Gv.suits(bs, y, Nc.Beside.frames(r, fs), g), E.entries.on(es, 0n, bs, s, T.Point.call{c}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, fs, e, l1, z0, (%q : E.Up(bs, Ss.Call.step(bs, c), _, fs); z1),
      (%Equal.sym(P.Fs(), T.Call.frames(Ss.Give.call(y, Nc.Beside.frames(r, fs))), Nc.Beside.frames(r, fs), B.give.frames(y, Nc.Beside.frames(r, fs))) : P.Over(_, fs); G.beside.over(r, fs)))))

def went.if(+bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +y: Fl.Val, +es: J.Entries(), m: T.Comes(bs, s, T.Beside.go(r, fs)), +a: E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, c), Nc.Beside.frames(r, fs)),
  +g: {Ss.Call.is_good(Ss.Give.call(y, Nc.Beside.frames(r, fs))) == True{} : Bool}, e: T.Entries.fine(es, bs, s, T.Point.call{c}, 0n), l: Fi.LowIn(es, 0n, fs), +q: Cc.Free(T.Offer.beside(o)), like: Nc.Beside.is_like(T.Offer.beside(o), r), w: Nc.Beside.gives(bs, T.Offer.beside(o), y), z: I.Took(bs, y, I.frame(r))) ->
  Either<T.Comes(bs, s, Fl.Step.wrong{}), Went(bs, s, r, fs, y, es)>:
  match z:
    case Inl{+h}:
      Inl{Cc.chain(bs, s, T.Beside.go(r, fs), Fl.Step.wrong{}, m, I.lost.comes(r, bs, y, fs, h, Fo.value.like(bs, T.Offer.beside(o), r, y, fs, q, like, w)))}
    case Inr{Tuple{+d, +t}}:
      +u = {I.got(fs, r, bs, T.Offer.beside(o), y, d, q, t, like, w) : E.Up(bs, T.Beside.go(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), fs)}
      Inr{went.rest(bs, s, c, r, fs, y, es, m, u, g, e, l, rest.of(r, bs, Ss.Call.step(bs, c), y, fs, d, t, a, u))}

def late.parts(+bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +y: Fl.Val, +es: J.Entries(), +more: J.Entries(), +g: {Ss.Call.is_good(c) == True{} : Bool},
  n: Gc.And(Fi.Nest(es, 0n, T.Call.frames(c)), Fi.Nest(Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}, J.Entries.deep(es, 0n), T.Call.frames(c))), k: Parted(es, 0n, bs, s, T.Point.call{c}, T.Entry{id, o, T.Phase.self{r}, fs}), v: T.Said.one(bs, o, y)) ->
  Either<T.Comes(bs, s, Fl.Step.wrong{}), Went(bs, s, r, fs, y, es)>:
  (n1, (n2, _)) = n
  (e, (f, (like, (m, (a, b))))) = k
  (_, (w0, +x)) = v
  w = Sd.gives.of(T.Offer.beside(o), bs, y, w0)
  +j = {B.on.over(T.Call.frames(c), Nc.Beside.frames(r, fs), b) : P.Over(T.Call.frames(c), Nc.Beside.frames(r, fs))}
  went.if(bs, s, c, o, r, fs, y, es, m, E.up.of(bs, T.Beside.go(r, fs), Ss.Call.step(bs, c), Nc.Beside.frames(r, fs), a), I.beside.good(r, y, fs, x, G.good.over(T.Call.frames(c), Nc.Beside.frames(r, fs), G.good.frames(c, g), j)), e,
    low(es, 0n, T.Call.frames(c), fs, E.over.trans(T.Call.frames(c), Nc.Beside.frames(r, fs), fs, j, G.beside.over(r, fs)), n2, n1), I.free.of(o, bs, G.fine.of(bs, o, f)), like, w, I.takes.or(bs, y, I.frame(r)))

def late.nest(+bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +y: Fl.Val, +es: J.Entries(), +more: J.Entries(), +g: {Ss.Call.is_good(c) == True{} : Bool},
  k: Fi.Nested(List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}), 0n, bs, s, T.Point.call{c}), v: T.Said.one(bs, o, y)) -> Either<T.Comes(bs, s, Fl.Step.wrong{}), Went(bs, s, r, fs, y, es)>:
  (e, n) = k
  late.parts(bs, s, c, id, o, r, fs, y, es, more, g, Fi.nest.first(es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}, 0n, T.Call.frames(c), n), parted(es, more, 0n, bs, s, T.Point.call{c}, T.Entry{id, o, T.Phase.self{r}, fs}, e), v)

# the program is wrong, or the task goes on with the value y in place of the call beside r
def late(+bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +y: Fl.Val, +es: J.Entries(), +more: J.Entries(),
  k: T.Task.fine(bs, s, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more})}), v: T.Said.one(bs, o, y)) -> Either<T.Comes(bs, s, Fl.Step.wrong{}), Went(bs, s, r, fs, y, es)>:
  (_, ((g, _), e)) = k
  late.nest(bs, s, c, id, o, r, fs, y, es, more, g, Fi.nested(List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}), 0n, bs, s, T.Point.call{c}, e), v)
