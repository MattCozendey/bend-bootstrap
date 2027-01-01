# Each offer that others work for is one of the program
# =====================================================
#
# A helper runs a call that the program may never come to. That this call is not wrong needs to know where the offer is from: its frame waits where a block ends in a run of the
# program, or in one of the call beside of another such offer (Real of lanes_live.bend). The text S says this of no offer, and it does not follow from it: the step of a stuck call
# does not say which frames wait below it (handover/right_case.bend of wip/lanesmajor). So each task keeps two facts: its own offer is one of the program, and each frame that waits
# below its call waits where a block ends (Held). Then an offer that is made for one of these frames is one of the program too, at any later time.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ./lanes_small.bend as Sm
import ./lanes_state.bend as T
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_tasks_steps.bend as G
import ./lanes_live.bend as V

def Own.real(+bs: T.Blocks(), +s: Fl.Step, own: Maybe<&2, T.Own>) -> Data:
  match own:
    case None{}:
      Unit
    case Some{T.Own{_, +o, _}}:
      V.Waited(bs, s, T.Offer.frame(o))

# the frame f waits where a block ends, in the run of the task: from the start s of the program, or from the call beside of the own offer on, before this call gives its value
def Frame.real(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +f: Fl.Frame) -> Data:
  match own:
    case None{}:
      V.Waits(bs, s, f)
    case Some{T.Own{_, +u, +gs}}:
      V.Waits.above(bs, T.Beside.go(T.Offer.beside(u), gs), Nc.Beside.frames(T.Offer.beside(u), gs), f)

# the frame that Rt.apply has for the other arguments: it only calls the function that it gets. So no call is beside it, and it is no offer. No block need end with it: when the
# function is stuck, it waits where none ends (lanes_apply_held.bend)
def Frame.calls(+bs: T.Blocks(), f: Fl.Frame) -> Data:
  match f:
    case Fl.Frame{+g, _}:
      Hp.Ex(Bool, t => {Fl.Block.find(bs, g) == Some{Fl.Block.apply(t)} : Maybe<&2, Fl.Block>})

# each of the frames fs is real or only calls, but for those below the own work
def Held(fs: T.Frames(), +own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+f, +rest}:
      Gc.And(Gc.Alt(Gc.Le(1n+E.Len(rest), T.Own.depth(own)), Gc.Alt(Frame.calls(bs, f), Frame.real(own, bs, s, f))), Held(rest, own, bs, s))

# the frames that wait, also those of the call beside that another lane has
def Point.all(p: T.Point) -> T.Frames():
  match p:
    case T.Point.call{c}:
      T.Call.frames(c)
    case T.Point.waits{_, _, r, fs}:
      Nc.Beside.frames(r, fs)

# the call c of the program itself: its frames are real, and it has no more words than the run (Small of ./lanes_small.bend)
def Root(+c: Ss.Call, +bs: T.Blocks(), +s: Fl.Step) -> Data:
  Gc.And(Held(T.Call.frames(c), None{}, bs, s), Sm.Small(bs, s, c))

# the call of the task holds no more words than the run of the program. The run need not come to a call that an offer has, so this is said without one only. The limit speaks of no other
def Small.at(own: Maybe<&2, T.Own>, p: T.Point, +bs: T.Blocks(), +s: Fl.Step) -> Data:
  match own p:
    case None{} T.Point.call{+c}:
      Sm.Small(bs, s, c)
    case _ _:
      Unit

def Task.real(+bs: T.Blocks(), +s: Fl.Step, t: T.Task) -> Data:
  match t:
    case T.Task{+own, _, +p, _}:
      Gc.And(Own.real(bs, s, own), Gc.And(Held(Point.all(p), own, bs, s), Small.at(own, p, bs, s)))

# the call from which the program goes on after a stop
def Check.real(+bs: T.Blocks(), +s: Fl.Step, ck: Maybe<&2, Ss.Call>) -> Data:
  match ck:
    case None{}:
      Unit
    case Some{+c}:
      Root(c, bs, s)

# the call beside of the offer has not started in this task
def Phase.waits(q: T.Phase) -> Bool:
  match q:
    case T.Phase.open{}:
      True{}
    case T.Phase.given{}:
      True{}
    case T.Phase.self{_}:
      False{}

# STATEMENT: an offer that waits among the entries of a fine task is one of the program, when the task is of the program
def Entry.real() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+p: T.Point -> @+es: List<&2, T.Entry> -> @+us: List<&2, T.Entry> -> @+id: Nat -> @+o: T.Offer -> @+q: T.Phase -> @+fs: T.Frames() ->
    {Phase.waits(q) == True{} : Bool} -> T.Task.fine(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, us})}) ->
      Task.real(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, us})}) -> V.Waited(bs, s, T.Offer.frame(o))

# STATEMENT: so the task that takes this offer is of the program too
def New.real() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+l: Nat -> @+id: Nat -> @+o: T.Offer -> @+fs: T.Frames() -> V.Waited(bs, s, T.Offer.frame(o)) -> Task.real(bs, s, T.Task.new(id, o, fs, l))

# The frames
# ----------

# how many frames the frames fs have below f: too few, or f only calls or is real
def At(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +f: Fl.Frame, +fs: P.Fs()) -> Data:
  Gc.Alt(Gc.Le(1n+E.Len(fs), T.Own.depth(own)), Gc.Alt(Frame.calls(bs, f), Frame.real(own, bs, s, f)))

def held.over(js: P.Fs(), +xs: P.Fs(), +own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, h: Held(P.On(js, xs), own, bs, s)) -> Held(xs, own, bs, s):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      (_, a) = h
      held.over(rest, xs, own, bs, s, a)

def held.down(+gs: P.Fs(), +xs: P.Fs(), +own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, o: P.Over(gs, xs), +h: Held(gs, own, bs, s)) -> Held(xs, own, bs, s):
  (+js, +e) = o
  held.over(js, xs, own, bs, s, (%e : Held(_, own, bs, s); h))

# frames that all are below the own work
def held.few(fs: P.Fs(), +own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +n: Gc.Le(E.Len(fs), T.Own.depth(own))) -> Held(fs, own, bs, s):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (Inl{n}, held.few(rest, own, bs, s, E.le.pred(E.Len(rest), T.Own.depth(own), n)))

def all.over(p: T.Point) -> P.Over(Point.all(p), T.Point.stay(p)):
  match p:
    case T.Point.call{+c}:
      E.over.refl(T.Call.frames(c))
    case T.Point.waits{+id, +o, +r, +fs}:
      G.beside.over(r, fs)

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

# a frame that only calls has no call beside it
def some.not(m: Maybe<&2, Nc.Beside>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def calls.none(k: Nat, ok: Bool, +bs: T.Blocks(), +t: Bool, +e: Fl.Val) -> {Nc.Beside.find(k, bs, Fl.Step.start(ok, Fl.Code.apply{t, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, e, Nil{}), [0n]) == None{} : Maybe<&2, Nc.Beside>}:
  match k ok:
    case 0n _:
      {==}
    case 1n+_ True{}:
      {==}
    case 1n+_ False{}:
      {==}

def calls.quiet(t: Bool, h: {Fk.Block.is_quiet(Fl.Block.apply(t)) == True{} : Bool}) -> Empty:
  match t:
    case True{}:
      K.ff(Empty, h)
    case False{}:
      K.ff(Empty, h)

def calls.not(+bs: T.Blocks(), o: T.Offer, h: T.Offer.fine(bs, o), c: Frame.calls(bs, T.Offer.frame(o))) -> Empty:
  match o h:
    case T.Offer{Fl.Frame{+g, +vs}, +b} Inr{Tuple{_, Tuple{+a, Tuple{+e0, Tuple{+w, _}}}}}:
      (+t, +e) = c
      calls.quiet(t, (%Equal.sym(Fl.Block, Fl.Block.apply(t), a, K.some.inj(Fl.Block, Fl.Block.apply(t), a, Equal.trans(Maybe<&2, Fl.Block>, Some{Fl.Block.apply(t)}, Fl.Block.find(bs, g), Some{a}, Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, g), Some{Fl.Block.apply(t)}, e), e0))) :
        {Fk.Block.is_quiet(_) == True{} : Bool}; w))
    case T.Offer{Fl.Frame{+g, +vs}, +b} Inl{h0}:
      (+k, +q) = h0
      (+t, +e) = c
      K.ff(Empty, Equal.cong(Maybe<&2, Nc.Beside>, Bool, m => some.not(m), None{}, Some{b}, Equal.trans(Maybe<&2, Nc.Beside>, None{}, Nc.Beside.find(k, bs, Fl.Step.enter(Some{Fl.Block.apply(t)}, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), [0n]), Some{b},
        Equal.sym(Maybe<&2, Nc.Beside>, Nc.Beside.find(k, bs, Fl.Step.enter(Some{Fl.Block.apply(t)}, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), [0n]), None{}, calls.none(k, Nat.is_eq(2n, Fl.Val.length(Fl.Val.con{Fl.Val.opq{}, vs})), bs, t, Fl.Val.con{Fl.Val.opq{}, vs})),
        (%e : {Nc.Beside.find(k, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), [0n]) == Some{b} : Maybe<&2, Nc.Beside>}; q))))

# an offer with a call beside, at a frame that waits in the program, is one of the program
def waited.real(+bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, +f: T.Offer.comes(bs, o), w: V.Waited(bs, s, T.Offer.frame(o))) -> V.Real(bs, s, o):
  match w:
    case Inl{a}:
      (0n, (G.fine.of(bs, o, f), a))
    case Inr{Tuple{+u, Tuple{+fs, Tuple{Tuple{+k, z}, a}}}}:
      (1n+k, (G.fine.of(bs, o, f), (u, (fs, (z, a)))))

def real.is(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +f: Fl.Frame, +c: Bl.Sure(own, bs), r: Own.real(bs, s, own), w: Frame.real(own, bs, s, f)) -> V.Waited(bs, s, f):
  match own:
    case None{}:
      Inl{w}
    case Some{T.Own{+j, +u, +gs}}:
      Inr{(u, (gs, (waited.real(bs, s, u, c, r), w)))}

def real.at(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, +fs: T.Frames(), +f: T.Offer.fine(bs, o), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +c: Bl.Sure(own, bs), r: Own.real(bs, s, own), a: At(own, bs, s, T.Offer.frame(o), fs)) -> V.Waited(bs, s, T.Offer.frame(o)):
  match a:
    case Inl{+l}:
      E.no.longer(V.Waited(bs, s, T.Offer.frame(o)), E.Len(fs), K.le.trans(1n+E.Len(fs), T.Own.depth(own), E.Len(fs), l, n))
    case Inr{Inl{+w}}:
      Empty.absurd(V.Waited(bs, s, T.Offer.frame(o)), calls.not(bs, o, f, w))
    case Inr{Inr{w}}:
      real.is(own, bs, s, T.Offer.frame(o), c, r, w)

def held.first(+f: Fl.Frame, +fs: P.Fs(), +own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, h: Held(Con{f, fs}, own, bs, s)) -> At(own, bs, s, f, fs):
  (a, _) = h
  a

# the offer o of a frame that waits in the task
def real.of(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), +f: T.Offer.fine(bs, o), +l: P.Over(T.Point.stay(p), Con{T.Offer.frame(o), fs}), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +c: Bl.Sure(own, bs), r: Gc.And(Own.real(bs, s, own), Held(Point.all(p), own, bs, s))) -> V.Waited(bs, s, T.Offer.frame(o)):
  (r1, +h) = r
  real.at(own, bs, s, o, fs, f, n, c, r1, held.first(T.Offer.frame(o), fs, own, bs, s,
    held.down(Point.all(p), Con{T.Offer.frame(o), fs}, own, bs, s, E.over.trans(Point.all(p), T.Point.stay(p), Con{T.Offer.frame(o), fs}, all.over(p), l), h)))

def parts(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), n: Gc.Le(T.Own.depth(own), E.Len(fs)), h: T.Offer.fine(bs, o) & T.On(T.Point.stay(p), Con{T.Offer.frame(o), fs}), +c: Bl.Sure(own, bs), r: Gc.And(Own.real(bs, s, own), Held(Point.all(p), own, bs, s))) -> V.Waited(bs, s, T.Offer.frame(o)):
  (f, l) = h
  real.of(own, bs, s, p, o, fs, f, B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, l), n, c, r)

def parts.sure(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +f: T.Offer.fine(bs, o), +l: P.Over(T.Point.stay(p), Con{T.Offer.frame(o), fs}), c: T.Task.comes(bs, s, own, p) & Bl.Sure(own, bs),
  r: Gc.And(Own.real(bs, s, own), Held(Point.all(p), own, bs, s))) -> V.Waited(bs, s, T.Offer.frame(o)):
  (_, +d) = c
  real.of(own, bs, s, p, o, fs, f, l, n, d, r)

def parts.at(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), h: T.Offer.fine(bs, o) & T.On(T.Point.stay(p), Con{T.Offer.frame(o), fs}), c: T.Task.comes(bs, s, own, p),
  r: Gc.And(Own.real(bs, s, own), Held(Point.all(p), own, bs, s))) -> V.Waited(bs, s, T.Offer.frame(o)):
  (+f, l) = h
  +v = {B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, l) : P.Over(T.Point.stay(p), Con{T.Offer.frame(o), fs})}
  parts.sure(own, bs, s, p, o, fs, n, f, v, Bl.sure(own, bs, s, p, Bl.deep(p, T.Offer.frame(o), fs, T.Own.depth(own), n, v), c), r)

def whole(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +p: T.Point, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), w: {Phase.waits(q) == True{} : Bool},
  k: Gc.Le(T.Own.depth(own), E.Len(fs)) & T.Entry.fine(bs, T.Task.start(bs, s, own), p, T.Entry{id, o, q, fs}), c: T.Task.comes(bs, s, own, p), r: Gc.And(Own.real(bs, s, own), Held(Point.all(p), own, bs, s))) -> V.Waited(bs, s, T.Offer.frame(o)):
  (+n, e) = k
  parts.at(own, bs, s, p, o, fs, n, entry.parts(q, bs, T.Task.start(bs, s, own), p, id, o, fs, w, e), c, r)

def entry.with(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +us: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), w: {Phase.waits(q) == True{} : Bool},
  k: T.Task.fine(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, us})}), r: Gc.And(Own.real(bs, s, own), Gc.And(Held(Point.all(p), own, bs, s), Small.at(own, p, bs, s)))) -> V.Waited(bs, s, T.Offer.frame(o)):
  (c, (_, e)) = k
  (ow, (he, _)) = r
  whole(bs, s, own, p, id, o, q, fs, w, pick(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), p, T.Entry{id, o, q, fs}, us, e), c, (ow, he))

def entry() -> Entry.real():
  +bs => +s => +own => +h => +p => +es => +us => +id => +o => +q => +fs => w => k => r => entry.with(bs, s, own, h, p, es, us, id, o, q, fs, w, k, r)

def enter.few(o: T.Offer, +fs: T.Frames()) -> Gc.Le(E.Len(T.Call.frames(T.Offer.enter(o, fs))), E.Len(Nc.Beside.frames(T.Offer.beside(o), fs))):
  match o:
    case T.Offer{Fl.Frame{+g, +vs}, +b}:
      E.beside.len(b, fs)

def new() -> New.real():
  +bs => +s => +l => +id => +o => +fs => r => (r, (held.few(T.Call.frames(T.Offer.enter(o, fs)), Some{T.Own{id, o, fs}}, bs, s, enter.few(o, fs)), Unit{}))
