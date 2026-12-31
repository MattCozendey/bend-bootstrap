# Each offer that others work for is one of the program
# =====================================================
#
# A helper runs a call that the program may never come to. That this call is not wrong needs to know where the offer is from: its frame waits in a run of the
# program, or in one of the call beside of another such offer. The text S says this of the entries of the program and of a task whose own offer is one of these.
# So only the own offer of a task has to keep it, and it does so from the step that makes the task on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ./lanes_state.bend as T
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E

# from the step t on, Flow comes to a point where the frame f waits on the frames gs, which are above the frames under
def Waits(+bs: T.Blocks(), +t: Fl.Step, +under: T.Frames(), +f: Fl.Frame) -> Type:
  Sigma<T.Point, p => Sigma<T.Frames(), gs => T.Comes(bs, t, T.Point.step(bs, p)) & T.On(T.Point.stay(p), Con{f, gs}) & T.On(gs, under)>>

# as Waits, and Flow stays above the frames under. So this is before a value comes back to them
def Waits.above(+bs: T.Blocks(), +t: Fl.Step, +under: T.Frames(), +f: Fl.Frame) -> Type:
  Sigma<T.Point, p => Sigma<T.Frames(), gs => T.Comes.above(bs, t, T.Point.step(bs, p), under) & T.On(T.Point.stay(p), Con{f, gs}) & T.On(gs, under)>>

# k: how many offers are between o and the program, which starts at s
def Is.real(k: Nat, +bs: T.Blocks(), +s: Fl.Step, +o: T.Offer) -> Type:
  match k:
    case 0n:
      T.Offer.fine(bs, o) & Waits(bs, s, Nil{}, T.Offer.frame(o))
    case 1n+m:
      T.Offer.fine(bs, o) & Sigma<T.Offer, u => Sigma<T.Frames(), fs => Is.real(m, bs, s, u) & Waits.above(bs, T.Beside.go(T.Offer.beside(u), fs), Nc.Beside.frames(T.Offer.beside(u), fs), T.Offer.frame(o))>>

def Real(+bs: T.Blocks(), +s: Fl.Step, +o: T.Offer) -> Type:
  Sigma<Nat, k => Is.real(k, bs, s, o)>

def Own.real(+bs: T.Blocks(), +s: Fl.Step, own: Maybe<&2, T.Own>) -> Type:
  match own:
    case None{}:
      Unit
    case Some{T.Own{_, o, _}}:
      Real(bs, s, o)

# the call beside of the offer has not started in this task
def Phase.waits(q: T.Phase) -> Bool:
  match q:
    case T.Phase.open{}:
      True{}
    case T.Phase.given{}:
      True{}
    case T.Phase.self{_}:
      False{}

# STATEMENT: an offer that waits among the entries of a fine task is one of the program, when the own offer of the task is one
def Entry.real() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+p: T.Point -> @+es: List<&2, T.Entry> -> @+us: List<&2, T.Entry> -> @+id: Nat -> @+o: T.Offer -> @+q: T.Phase -> @+fs: T.Frames() ->
    {Phase.waits(q) == True{} : Bool} -> T.Task.fine(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, us})}) -> Own.real(bs, s, own) -> Real(bs, s, o)

# STATEMENT: so the task that takes this offer has a real one too
def New.real() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+p: T.Point -> @+es: List<&2, T.Entry> -> @+us: List<&2, T.Entry> -> @+id: Nat -> @+o: T.Offer -> @+q: T.Phase -> @+fs: T.Frames() ->
    {Phase.waits(q) == True{} : Bool} -> T.Task.fine(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, us})}) -> Own.real(bs, s, own) -> Own.real(bs, s, Some{T.Own{id, o, fs}})

# Frames
# ------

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

# The entry
# ---------

def pick.up(+n: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +e: T.Entry, +m: Nat, a: Gc.Le(n, m), h: Gc.Le(m, E.Len(T.Entry.under(e))) & T.Entry.fine(bs, s, p, e)) -> Gc.Le(n, E.Len(T.Entry.under(e))) & T.Entry.fine(bs, s, p, e):
  (b, c) = h
  (K.le.trans(n, m, E.Len(T.Entry.under(e)), a, b), c)

def pick(es: List<&2, T.Entry>, +n: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +e: T.Entry, +us: List<&2, T.Entry>, h: T.Entries.fine(List.append(&2, T.Entry, es, Con{e, us}), bs, s, p, n)) -> Gc.Le(n, E.Len(T.Entry.under(e))) & T.Entry.fine(bs, s, p, e):
  match es:
    case Nil{}:
      (a, (b, _)) = h
      (a, b)
    case Con{+x, +rest}:
      (+a, (_, c)) = h
      pick.up(n, bs, s, p, e, T.Entry.depth(x), K.le.trans(n, E.Len(T.Entry.under(x)), T.Entry.depth(x), a, K.le.trans(E.Len(T.Entry.under(x)), 1n+E.Len(T.Entry.under(x)), T.Entry.depth(x), K.le.right(1n, E.Len(T.Entry.under(x))), E.under.depth(x))), pick(rest, T.Entry.depth(x), bs, s, p, e, us, c))

def entry.parts(q: T.Phase, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +id: Nat, +o: T.Offer, +fs: T.Frames(), w: {Phase.waits(q) == True{} : Bool}, h: T.Entry.fine(bs, s, p, T.Entry{id, o, q, fs})) -> T.Offer.fine(bs, o) & T.On(T.Point.stay(p), Con{T.Offer.frame(o), fs}):
  match q:
    case T.Phase.open{}:
      h
    case T.Phase.given{}:
      h
    case T.Phase.self{+r}:
      K.ff(T.Offer.fine(bs, o) & T.On(T.Point.stay(p), Con{T.Offer.frame(o), fs}), w)

def on.nil(+fs: T.Frames()) -> T.On(fs, Nil{}):
  (fs, Equal.sym(T.Frames(), List.append(&2, Fl.Frame, fs, Nil{}), fs, K.app.nil(Fl.Frame, fs)))

def enter.stay(u: T.Offer, +gs: T.Frames()) -> {T.Point.stay(T.Point.call{T.Offer.enter(u, gs)}) == Con{T.Offer.frame(u), gs} : T.Frames()}:
  match u:
    case T.Offer{Fl.Frame{_, _}, _}:
      {==}

def own.which(+bs: T.Blocks(), +s: Fl.Step, +u: T.Offer, +gs: T.Frames(), +p: T.Point, +o: T.Offer, +fs: T.Frames(), +k: Nat, r: Is.real(k, bs, s, u), f: T.Offer.fine(bs, o), +l: P.Over(T.Point.stay(p), Con{T.Offer.frame(o), fs}), +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(u), gs)), E.Len(fs)),
  h: Either<{p == T.Point.call{T.Offer.enter(u, gs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(u), gs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(u), gs)) & T.On(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(u), gs))>) -> Real(bs, s, o):
  match h:
    case Inl{q}:
      E.no.longer(Real(bs, s, o), E.Len(gs), K.le.trans(1n+E.Len(gs), E.Len(Nc.Beside.frames(T.Offer.beside(u), gs)), E.Len(gs), E.beside.len(T.Offer.beside(u), gs), K.le.trans(E.Len(Nc.Beside.frames(T.Offer.beside(u), gs)), E.Len(fs), E.Len(gs), n,
        E.over.len(Con{T.Offer.frame(u), gs}, Con{T.Offer.frame(o), fs}, (%enter.stay(u, gs) : P.Over(_, Con{T.Offer.frame(o), fs}); %q : P.Over(T.Point.stay(_), Con{T.Offer.frame(o), fs}); l)))))
    case Inr{w}:
      (c, z) = w
      (1n+k, (f, (u, (gs, (r, (p, (fs, (c, (B.over.on(T.Point.stay(p), Con{T.Offer.frame(o), fs}, l),
        B.over.on(fs, Nc.Beside.frames(T.Offer.beside(u), gs), tail(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(u), gs), T.Offer.frame(o), fs, l, B.on.over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(u), gs), z), n)))))))))))

def task.real(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), c: T.Task.comes(bs, s, own, p), n: Gc.Le(T.Own.depth(own), E.Len(fs)), h: T.Offer.fine(bs, o) & T.On(T.Point.stay(p), Con{T.Offer.frame(o), fs}), r: Own.real(bs, s, own)) -> Real(bs, s, o):
  match own:
    case None{}:
      (f, l) = h
      (0n, (f, (p, (fs, (c, (l, on.nil(fs)))))))
    case Some{T.Own{+j, +u, +gs}}:
      (_, w) = c
      (f, l) = h
      (+k, z) = r
      own.which(bs, s, u, gs, p, o, fs, k, z, f, B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, l), n, w)

def parts(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), w: {Phase.waits(q) == True{} : Bool}, c: T.Task.comes(bs, s, own, p), h: Gc.Le(T.Own.depth(own), E.Len(fs)) & T.Entry.fine(bs, T.Task.start(bs, s, own), p, T.Entry{id, o, q, fs}), r: Own.real(bs, s, own)) -> Real(bs, s, o):
  (n, e) = h
  task.real(own, bs, s, p, o, fs, c, n, entry.parts(q, bs, T.Task.start(bs, s, own), p, id, o, fs, w, e), r)

def whole(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +us: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), w: {Phase.waits(q) == True{} : Bool},
  k: T.Task.fine(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, us})}), r: Own.real(bs, s, own)) -> Real(bs, s, o):
  (c, (_, e)) = k
  parts(own, bs, s, p, id, o, q, fs, w, c, pick(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), p, T.Entry{id, o, q, fs}, us, e), r)

def entry() -> Entry.real():
  +bs => +s => +own => +h => +p => +es => +us => +id => +o => +q => +fs => w => k => r => whole(bs, s, own, h, p, es, us, id, o, q, fs, w, k, r)

def new() -> New.real():
  +bs => +s => +own => +h => +p => +es => +us => +id => +o => +q => +fs => w => k => r => whole(bs, s, own, h, p, es, us, id, o, q, fs, w, k, r)
