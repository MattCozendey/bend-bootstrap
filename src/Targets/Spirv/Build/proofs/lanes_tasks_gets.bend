# What a task of the lanes does: it gets the value of the call beside, runs this call itself, or gives its own value
# ================================================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_waits.bend as H
import ./lanes_there_gives.bend as Gv

def is_wait(p: T.Point) -> Bool:
  match p:
    case T.Point.waits{_, _, _, _}:
      True{}
    case T.Point.call{_}:
      False{}

def is_nil(fs: P.Fs()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def env(f: Fl.Frame) -> Fl.Val:
  match f:
    case Fl.Frame{_, vs}:
      vs

def frame(r: Nc.Beside) -> Fl.Frame:
  match r:
    case Nc.Beside{_, _, _, g, _, _}:
      g

# A task that waited goes on
# --------------------------

def go.zero(+bs: P.Bls(), +r: Nc.Beside, +fs: P.Fs()) -> Ss.Above(0n, bs, T.Beside.go(r, fs), Nc.Beside.frames(r, fs)):
  match r:
    case Nc.Beside{_, _, _, _, _, _}:
      (Nil{}, {==})

def go.low(+bs: P.Bls(), +r: Nc.Beside, +fs: P.Fs()) -> Ss.Above(0n, bs, T.Beside.go(r, fs), fs):
  E.zero.down(bs, T.Beside.go(r, fs), Nc.Beside.frames(r, fs), fs, go.zero(bs, r, fs), G.beside.over(r, fs))

def no.call(-X: Type, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +c: Ss.Call, q: {T.Point.waits{id, o, r, fs} == T.Point.call{c} : T.Point}) -> X:
  K.ft(X, Equal.cong(T.Point, Bool, z => is_wait(z), T.Point.waits{id, o, r, fs}, T.Point.call{c}, q))

# where the task of a call beside has come from, when it waits
def Behind(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +r: Nc.Beside, +fs: P.Fs()) -> Data:
  Gc.And(G.Fine(bs, o), Gc.And(E.Up(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), Nc.Beside.frames(T.Offer.beside(o), gs)), P.Over(fs, Nc.Beside.frames(T.Offer.beside(o), gs))))

def behind.of(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +id: Nat, +o1: T.Offer, +r: Nc.Beside, +fs: P.Fs(), a: T.Offer.comes(bs, o),
  e: Either<{T.Point.waits{id, o1, r, fs} == T.Point.call{T.Offer.enter(o, gs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), Nc.Beside.frames(T.Offer.beside(o), gs)) & T.On(fs, Nc.Beside.frames(T.Offer.beside(o), gs))>) -> Behind(bs, o, gs, r, fs):
  match e:
    case Inl{q}:
      no.call(Behind(bs, o, gs, r, fs), id, o1, r, fs, T.Offer.enter(o, gs), q)
    case Inr{Tuple{c, l}}:
      (G.fine.of(bs, o, a), (E.up.of(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), Nc.Beside.frames(T.Offer.beside(o), gs), c), B.on.over(fs, Nc.Beside.frames(T.Offer.beside(o), gs), l)))

def behind.works(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +id: Nat, +o1: T.Offer, +r: Nc.Beside, +fs: P.Fs(), k: Bl.Works(bs, o, gs, T.Point.waits{id, o1, r, fs})) -> Behind(bs, o, gs, r, fs):
  (a, e) = k
  behind.of(bs, o, gs, id, o1, r, fs, a, e)

# what the own work of a task that waits says, to use it more than once
def Mine(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs()) -> Data:
  match own:
    case None{}:
      Hp.Ex(Nat, n => {Fl.State.run(n, bs, s) == T.Beside.go(r, fs) : Fl.Step})
    case Some{T.Own{_, +o, +gs}}:
      Behind(bs, o, gs, r, fs)

def mine.of(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +id: Nat, +o1: T.Offer, +r: Nc.Beside, +fs: P.Fs(), k: T.Task.comes(bs, s, own, T.Point.waits{id, o1, r, fs})) -> Mine(own, bs, s, r, fs):
  match own:
    case None{}:
      (+n, q) = k
      (n, q)
    case Some{T.Own{_, +o, +gs}}:
      behind.works(bs, o, gs, id, o1, r, fs, Bl.works(bs, o, gs, T.Point.waits{id, o1, r, fs}, +q => Bl.waits(bs, o, gs, id, o1, r, fs, q), k))

# the own work takes less than the frames below the call beside
def mine.room(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs(), k: Mine(own, bs, s, r, fs)) -> Gc.Le(T.Own.depth(own), E.Len(fs)):
  match own:
    case None{}:
      K.le.of_zero(E.Len(fs))
    case Some{T.Own{_, +o, +gs}}:
      (_, (_, v)) = k
      E.over.len(fs, Nc.Beside.frames(T.Offer.beside(o), gs), v)

def data.comes(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, k: Hp.Ex(Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step})) -> T.Comes(bs, s, t):
  (+n, q) = k
  (n, q)

# it goes on to the call e
def mine.on(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs(), +e: Ss.Call, k: Mine(own, bs, s, r, fs), +w: E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, e), fs), +v: P.Over(T.Call.frames(e), fs)) -> T.Task.comes(bs, s, own, T.Point.call{e}):
  match own:
    case None{}:
      Cc.chain(bs, s, T.Beside.go(r, fs), Ss.Call.step(bs, e), data.comes(bs, s, T.Beside.go(r, fs), k), G.up.comes(bs, T.Beside.go(r, fs), Ss.Call.step(bs, e), fs, w))
    case Some{T.Own{_, +o, +gs}}:
      (f, (u, +l)) = k
      Inr{(G.fine.to(bs, o, f), Inr{(E.self.on(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), Ss.Call.step(bs, e), Nc.Beside.frames(T.Offer.beside(o), gs), E.up.to(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), Nc.Beside.frames(T.Offer.beside(o), gs), u),
          E.zero.down(bs, T.Beside.go(r, fs), fs, Nc.Beside.frames(T.Offer.beside(o), gs), go.low(bs, r, fs), l), E.up.down(bs, T.Beside.go(r, fs), Ss.Call.step(bs, e), fs, Nc.Beside.frames(T.Offer.beside(o), gs), w, l)),
        B.over.on(T.Call.frames(e), Nc.Beside.frames(T.Offer.beside(o), gs), E.over.trans(T.Call.frames(e), fs, Nc.Beside.frames(T.Offer.beside(o), gs), v, l)))})}

def mine.wrong(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs(), k: Mine(own, bs, s, r, fs), w: C.Reaches(bs, T.Beside.go(r, fs), Fl.Step.wrong{})) -> S.Task.wrong(bs, s, own):
  match own:
    case None{}:
      Cc.chain(bs, s, T.Beside.go(r, fs), Fl.Step.wrong{}, data.comes(bs, s, T.Beside.go(r, fs), k), w)
    case Some{T.Own{_, +o, +gs}}:
      (_, (u, _)) = k
      Cc.chain(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), Fl.Step.wrong{}, G.up.comes(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), Nc.Beside.frames(T.Offer.beside(o), gs), u), w)

# the start of the task comes to the call beside
def way.comes(+bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +r: Nc.Beside, +fs: P.Fs(), w: H.Way(bs, Ss.Give.call(x, Con{f, fs}), r, fs)) -> T.Comes(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), T.Beside.go(r, fs)):
  (_, u) = w
  G.up.comes(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), T.Beside.go(r, fs), fs, u)

def enter.comes(o: T.Offer, +bs: P.Bls(), +gs: P.Fs(), f: G.Fine(bs, o)) -> T.Comes(bs, Ss.Call.step(bs, T.Offer.enter(o, gs)), T.Beside.go(T.Offer.beside(o), gs)):
  match o:
    case T.Offer{+g, +b}:
      (+k, +at) = f
      way.comes(bs, g, Fl.Val.opq{}, b, gs, H.way(k, bs, g, Fl.Val.opq{}, b, gs, at))

def mine.begin(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs(), k: Mine(own, bs, s, r, fs)) -> T.Comes(bs, T.Task.start(bs, s, own), T.Beside.go(r, fs)):
  match own:
    case None{}:
      data.comes(bs, s, T.Beside.go(r, fs), k)
    case Some{T.Own{_, +o, +gs}}:
      (f, (u, _)) = k
      Cc.chain(bs, Ss.Call.step(bs, T.Offer.enter(o, gs)), T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), enter.comes(o, bs, gs, f), G.up.comes(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, fs), Nc.Beside.frames(T.Offer.beside(o), gs), u))

# the entries of a task that waits, with their frames
def Lows(es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point) -> Type:
  T.Entries.fine(es, bs, s, p, n) & S.Entries.low(es, T.Point.stay(p))

def lows.con(+x: T.Entry, +rest: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, a: Gc.Le(n, E.Len(T.Entry.under(x))), k: T.Entry.fine(bs, s, p, x) & E.Entry.is_low(T.Point.stay(p), x), ih: Lows(rest, T.Entry.depth(x), bs, s, p)) -> Lows(Con{x, rest}, n, bs, s, p):
  (b, +l) = k
  (c, d) = ih
  ((a, (b, c)), (E.low.to(x, T.Point.stay(p), l), d))

def lows(es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, h: T.Entries.fine(es, bs, s, p, n)) -> Lows(es, n, bs, s, p):
  match es:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{+x, +rest}:
      (a, (b, c)) = h
      lows.con(x, rest, n, bs, s, p, a, H.entry.keep(x, bs, s, p, b), lows(rest, T.Entry.depth(x), bs, s, p, c))

def lows.on(+es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +e: Ss.Call, k: Lows(es, n, bs, s, T.Point.waits{id, o, r, fs}), +w: E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, e), fs), +v: P.Over(T.Call.frames(e), fs)) -> T.Entries.fine(es, bs, s, T.Point.call{e}, n):
  (h, l) = k
  E.entries.on(es, n, bs, s, T.Point.waits{id, o, r, fs}, T.Point.call{e}, fs, h, l, go.low(bs, r, fs), w, v)

# THE FIRST LANE RUNS THE CALL BESIDE ITSELF
# ------------------------------------------

def snoc.con(+x: T.Entry, +rest: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +e: Ss.Call, a: Gc.Le(n, E.Len(T.Entry.under(x))), b: T.Entry.fine(bs, s, T.Point.waits{id, o, r, fs}, x), +l: E.Entry.is_low(fs, x),
  +w: E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, e), fs), +v: P.Over(T.Call.frames(e), fs), ih: Gc.Le(T.Entry.depth(x), E.Len(fs)) -> T.Entries.fine(List.append(&2, T.Entry, rest, [T.Entry{id, o, T.Phase.self{r}, fs}]), bs, s, T.Point.call{e}, T.Entry.depth(x))) ->
  T.Entries.fine(List.append(&2, T.Entry, Con{x, rest}, [T.Entry{id, o, T.Phase.self{r}, fs}]), bs, s, T.Point.call{e}, n):
  (a, (E.entry.on(x, bs, s, T.Point.waits{id, o, r, fs}, T.Point.call{e}, fs, b, l, go.low(bs, r, fs), w, v), ih(E.depth.fits(x, fs, l))))

def snoc(es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +e: Ss.Call, h: T.Entries.fine(es, bs, s, T.Point.waits{id, o, r, fs}, n), l: S.Entries.low(es, fs), +w: E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, e), fs), +v: P.Over(T.Call.frames(e), fs),
  z: T.Entry.fine(bs, s, T.Point.call{e}, T.Entry{id, o, T.Phase.self{r}, fs}), +m: Gc.Le(n, E.Len(fs))) -> T.Entries.fine(List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}]), bs, s, T.Point.call{e}, n):
  match es:
    case Nil{}:
      (m, (z, Unit{}))
    case Con{+x, +rest}:
      (a, (b, c)) = h
      (l0, l1) = l
      snoc.con(x, rest, n, bs, s, id, o, r, fs, e, a, b, E.low.of(x, fs, l0), w, v, q => snoc(rest, T.Entry.depth(x), bs, s, id, o, r, fs, e, c, l1, w, v, z, q))

def snoc.lows(+es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +e: Ss.Call, k: Lows(es, n, bs, s, T.Point.waits{id, o, r, fs}), +w: E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, e), fs), +v: P.Over(T.Call.frames(e), fs),
  z: T.Entry.fine(bs, s, T.Point.call{e}, T.Entry{id, o, T.Phase.self{r}, fs}), +m: Gc.Le(n, E.Len(fs))) -> T.Entries.fine(List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}]), bs, s, T.Point.call{e}, n):
  (h, l) = k
  snoc(es, n, bs, s, id, o, r, fs, e, h, l, w, v, z, m)

def Suits(+bs: P.Bls(), +o: T.Offer, +r: Nc.Beside, +fs: P.Fs()) -> Type:
  T.Offer.comes(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & G.Good(Nc.Beside.frames(r, fs))

def suits.of(h: T.Hand, +bs: P.Bls(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), k: T.Point.suits(bs, T.Point.waits{id, o, r, fs}, h)) -> Suits(bs, o, r, fs):
  match h:
    case T.Hand.runs{_}:
      Empty.absurd(Suits(bs, o, r, fs), k)
    case T.Hand.parks{}:
      k
    case T.Hand.leaves{_}:
      k
    case T.Hand.left{}:
      k

def alone.with(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +d: Ss.Call, +m: Mine(own, bs, s, r, fs), k: Suits(bs, o, r, fs), e: Lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}),
  +good: T.Call.suits(bs, d), +w: E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)), +v: P.Over(T.Call.frames(d), Nc.Beside.frames(r, fs))) ->
  T.Task.fine(bs, s, T.Task{own, T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])}):
  (f, (l, _)) = k
  +w0 = {E.up.down(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs), fs, w, G.beside.over(r, fs)) : E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), fs)}
  +v0 = {E.over.trans(T.Call.frames(d), Nc.Beside.frames(r, fs), fs, v, G.beside.over(r, fs)) : P.Over(T.Call.frames(d), fs)}
  (mine.on(own, bs, s, r, fs, d, m, w0, v0), (good, snoc.lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), id, o, r, fs, d, e, w0, v0,
    (f, (l, (mine.begin(own, bs, s, r, fs, m), (E.up.to(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs), w), B.over.on(T.Call.frames(d), Nc.Beside.frames(r, fs), v))))), mine.room(own, bs, s, r, fs, m))))

def alone.whole(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +d: Ss.Call, k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}),
  +good: T.Call.suits(bs, d), w: T.Comes.above(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)), v: T.On(T.Call.frames(d), Nc.Beside.frames(r, fs))) ->
  T.Task.fine(bs, s, T.Task{own, T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])}):
  (a, (b, c)) = k
  alone.with(bs, s, own, id, o, r, fs, es, d, mine.of(own, bs, s, id, o, r, fs, a), suits.of(h, bs, id, o, r, fs, b), lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}, c), good,
    E.up.of(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs), w), B.on.over(T.Call.frames(d), Nc.Beside.frames(r, fs), v))

def alone() -> S.Alone.fine():
  +bs => +s => +own => +h => +id => +o => +r => +fs => +es => +d => k => +good => w => v => alone.whole(bs, s, own, h, id, o, r, fs, es, d, k, good, w, v)

# Whether a frame takes a value
# -----------------------------

# the frame g takes y: its block starts with the code c
def Takes(+bs: P.Bls(), +y: Fl.Val, +g: Fl.Frame, +c: Fl.Code) -> Data:
  {Fl.Step.ret(bs, y, [g]) == Fl.Step.next{Fl.State{c, Fl.Val.con{y, env(g)}, Nil{}}} : Fl.Step}

def Lost(+bs: P.Bls(), +y: Fl.Val, +g: Fl.Frame) -> Data:
  {Fl.Step.ret(bs, y, [g]) == Fl.Step.wrong{} : Fl.Step}

def Took(+bs: P.Bls(), +y: Fl.Val, +g: Fl.Frame) -> Data:
  Gc.Alt(Lost(bs, y, g), Hp.Ex(Fl.Code, c => Takes(bs, y, g, c)))

def or.start(ok: Bool, +c: Fl.Code, +vs: Fl.Val) -> Gc.Alt({Fl.Step.start(ok, c, vs, Nil{}) == Fl.Step.wrong{} : Fl.Step}, Hp.Ex(Fl.Code, d => {Fl.Step.start(ok, c, vs, Nil{}) == Fl.Step.next{Fl.State{d, vs, Nil{}}} : Fl.Step})):
  match ok:
    case True{}:
      Inr{(c, {==})}
    case False{}:
      Inl{{==}}

def or.enter(b: Maybe<&2, Fl.Block>, +vs: Fl.Val) -> Gc.Alt({Fl.Step.enter(b, Fl.Way.frame{}, vs, Nil{}) == Fl.Step.wrong{} : Fl.Step}, Hp.Ex(Fl.Code, d => {Fl.Step.enter(b, Fl.Way.frame{}, vs, Nil{}) == Fl.Step.next{Fl.State{d, vs, Nil{}}} : Fl.Step})):
  match b:
    case Some{Fl.Block{_, +w, +n, +c}}:
      or.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs)
    case None{}:
      Inl{{==}}

def takes.or(+bs: P.Bls(), +y: Fl.Val, g: Fl.Frame) -> Took(bs, y, g):
  match g:
    case Fl.Frame{+f, +vs}:
      or.enter(Fl.Block.find(bs, f), Fl.Val.con{y, vs})

# the same on all frames below it
def start.all(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +d: Fl.Code, +fs: P.Fs(), h: {Fl.Step.start(ok, c, vs, Nil{}) == Fl.Step.next{Fl.State{d, vs, Nil{}}} : Fl.Step}) -> {Fl.Step.start(ok, c, vs, fs) == Fl.Step.next{Fl.State{d, vs, fs}} : Fl.Step}:
  match ok:
    case True{}:
      Equal.cong(Fl.Step, Fl.Step, z => Fl.Step.next{Fl.State{Lp.Step.code(z), vs, fs}}, Fl.Step.next{Fl.State{c, vs, Nil{}}}, Fl.Step.next{Fl.State{d, vs, Nil{}}}, h)
    case False{}:
      K.ft({Fl.Step.wrong{} == Fl.Step.next{Fl.State{d, vs, fs}} : Fl.Step}, Equal.sym(Bool, False{}, True{}, Equal.cong(Fl.Step, Bool, z => Rf.is_next(z), Fl.Step.wrong{}, Fl.Step.next{Fl.State{d, vs, Nil{}}}, h)))

def enter.all(b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +d: Fl.Code, +fs: P.Fs(), h: {Fl.Step.enter(b, Fl.Way.frame{}, vs, Nil{}) == Fl.Step.next{Fl.State{d, vs, Nil{}}} : Fl.Step}) -> {Fl.Step.enter(b, Fl.Way.frame{}, vs, fs) == Fl.Step.next{Fl.State{d, vs, fs}} : Fl.Step}:
  match b:
    case Some{Fl.Block{_, +w, +n, +c}}:
      start.all(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, d, fs, h)
    case None{}:
      K.ft({Fl.Step.wrong{} == Fl.Step.next{Fl.State{d, vs, fs}} : Fl.Step}, Equal.sym(Bool, False{}, True{}, Equal.cong(Fl.Step, Bool, z => Rf.is_next(z), Fl.Step.wrong{}, Fl.Step.next{Fl.State{d, vs, Nil{}}}, h)))

def takes.all(+bs: P.Bls(), +y: Fl.Val, g: Fl.Frame, +c: Fl.Code, +fs: P.Fs(), h: Takes(bs, y, g, c)) -> {Fl.Step.ret(bs, y, Con{g, fs}) == Fl.Step.next{Fl.State{c, Fl.Val.con{y, env(g)}, fs}} : Fl.Step}:
  match g:
    case Fl.Frame{+f, +vs}:
      enter.all(Fl.Block.find(bs, f), Fl.Val.con{y, vs}, c, fs, h)

def start.lost(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: P.Fs(), h: {Fl.Step.start(ok, c, vs, Nil{}) == Fl.Step.wrong{} : Fl.Step}) -> {Fl.Step.start(ok, c, vs, fs) == Fl.Step.wrong{} : Fl.Step}:
  match ok:
    case True{}:
      K.ft({Fl.Step.next{Fl.State{c, vs, fs}} == Fl.Step.wrong{} : Fl.Step}, Equal.cong(Fl.Step, Bool, z => Rf.is_next(z), Fl.Step.next{Fl.State{c, vs, Nil{}}}, Fl.Step.wrong{}, h))
    case False{}:
      {==}

def enter.lost(b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: P.Fs(), h: {Fl.Step.enter(b, Fl.Way.frame{}, vs, Nil{}) == Fl.Step.wrong{} : Fl.Step}) -> {Fl.Step.enter(b, Fl.Way.frame{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}:
  match b:
    case Some{Fl.Block{_, +w, +n, +c}}:
      start.lost(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, h)
    case None{}:
      {==}

def lost.all(+bs: P.Bls(), +y: Fl.Val, g: Fl.Frame, +fs: P.Fs(), h: Lost(bs, y, g)) -> {Fl.Step.ret(bs, y, Con{g, fs}) == Fl.Step.wrong{} : Fl.Step}:
  match g:
    case Fl.Frame{+f, +vs}:
      enter.lost(Fl.Block.find(bs, f), Fl.Val.con{y, vs}, fs, h)

# THE VALUE IS THERE
# ------------------

def before.next(s: Fl.State, +n: Nat, +bs: P.Bls(), ih: Ss.Above(n, bs, Fl.State.step(bs, s), Nil{})) -> Ss.Above(1n+n, bs, Fl.Step.next{s}, Nil{}):
  match s:
    case Fl.State{+c, +e, +gs}:
      ((gs, Equal.sym(P.Fs(), P.On(gs, Nil{}), gs, K.app.nil(Fl.Frame, gs))), ih)

# a run that still goes on takes none of no frames
def nil.above(n: Nat, +bs: P.Bls(), s: Fl.Step, +h: P.Goes(n, bs, s)) -> Ss.Above(n, bs, s, Nil{}):
  match n s:
    case 0n Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (gs, Equal.sym(P.Fs(), P.On(gs, Nil{}), gs, K.app.nil(Fl.Frame, gs)))
    case 1n+(+m) Fl.Step.next{+t}:
      before.next(t, m, bs, nil.above(m, bs, Fl.State.step(bs, t), h))
    case 0n Fl.Step.done{+v}:
      K.ff(Empty, h)
    case 0n Fl.Step.stuck{}:
      K.ff(Empty, h)
    case 0n Fl.Step.wrong{}:
      K.ff(Empty, h)
    case 1n+(+m) Fl.Step.done{+v}:
      K.ff(Empty, h)
    case 1n+(+m) Fl.Step.stuck{}:
      K.ff(Empty, h)
    case 1n+(+m) Fl.Step.wrong{}:
      K.ff(Empty, h)

def next.goes(+n: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.State, q: {Fl.State.run(n, bs, s) == Fl.Step.next{t} : Fl.Step}) -> P.Goes(n, bs, s):
  %Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.Step.next{t}, q) : {Rf.is_next(_) == True{} : Bool}
  {==}

# from a run on the frame that takes no value to one on fs
def low.up(fs: P.Fs(), +n: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +d: Fl.Code, +u: Fl.Val, +ks: P.Fs(), +q: {Fl.State.run(n, bs, P.At(c, e, js, [P.Low.frame(bs)])) == P.At(d, u, ks, [P.Low.frame(bs)]) : Fl.Step}, some: {is_nil(fs) == False{} : Bool}) -> E.Up(bs, P.At(c, e, js, fs), P.At(d, u, ks, fs), fs):
  match fs:
    case Nil{}:
      K.ft(E.Up(bs, P.At(c, e, js, Nil{}), P.At(d, u, ks, Nil{}), Nil{}), some)
    case Con{+f, +rest}:
      +g = {next.goes(n, bs, P.At(c, e, js, [P.Low.frame(bs)]), Fl.State{d, u, P.On(ks, [P.Low.frame(bs)])}, q) : P.Goes(n, bs, P.At(c, e, js, [P.Low.frame(bs)]))}
      +a = {P.rise(n, 0n, n, bs, c, e, js, [P.Low.frame(bs)], {==}, g, g) : Ss.Above(n, bs, P.At(c, e, js, [P.Low.frame(bs)]), [P.Low.frame(bs)])}
      +r = {Lp.all(n, bs, Ex.Out.on{c, e, js}, d, u, ks, P.Low.frame(bs), Nil{}, a, q, f, rest) : {Fl.State.run(n, bs, P.At(c, e, js, Con{f, rest})) == P.At(d, u, ks, Con{f, rest}) : Fl.Step}}
      (n, (r, H.above.less(n, bs, P.At(c, e, js, Con{f, rest}), Con{f, rest}, P.rise(n, 0n, n, bs, c, e, js, Con{f, rest}, {==}, g, next.goes(n, bs, P.At(c, e, js, Con{f, rest}), Fl.State{d, u, P.On(ks, Con{f, rest})}, r)))))

def got.low(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +g: Fl.Frame, +js: P.Fs(), +y: Fl.Val, +d: Fl.Code, +fs: P.Fs(), +t: Takes(bs, y, g, d), some: {is_nil(fs) == False{} : Bool}, h: C.Reaches(bs, P.At(c, e, Con{g, js}, [P.Low.frame(bs)]), Fl.Step.ret(bs, y, Con{g, P.On(js, [P.Low.frame(bs)])}))) ->
  E.Up(bs, P.At(c, e, Con{g, js}, fs), Fl.Step.ret(bs, y, Con{g, P.On(js, fs)}), fs):
  (+n, q) = h
  %Equal.sym(Fl.Step, Fl.Step.ret(bs, y, Con{g, P.On(js, fs)}), P.At(d, Fl.Val.con{y, env(g)}, js, fs), takes.all(bs, y, g, d, P.On(js, fs), t)) : E.Up(bs, P.At(c, e, Con{g, js}, fs), _, fs)
  low.up(fs, n, bs, c, e, Con{g, js}, d, Fl.Val.con{y, env(g)}, js, Equal.trans(Fl.Step, Fl.State.run(n, bs, P.At(c, e, Con{g, js}, [P.Low.frame(bs)])), Fl.Step.ret(bs, y, Con{g, P.On(js, [P.Low.frame(bs)])}), P.At(d, Fl.Val.con{y, env(g)}, js, [P.Low.frame(bs)]), q, takes.all(bs, y, g, d, P.On(js, [P.Low.frame(bs)]), t)), some)

def got.nil(+bs: P.Bls(), +s: Fl.Step, +g: Fl.Frame, +gs: P.Fs(), +y: Fl.Val, +d: Fl.Code, +t: Takes(bs, y, g, d), h: C.Reaches(bs, s, Fl.Step.ret(bs, y, Con{g, gs}))) -> E.Up(bs, s, Fl.Step.ret(bs, y, Con{g, gs}), Nil{}):
  (+n, +q) = h
  (n, (q, H.above.less(n, bs, s, Nil{}, nil.above(n, bs, s, next.goes(n, bs, s, Fl.State{d, Fl.Val.con{y, env(g)}, gs}, Equal.trans(Fl.Step, Fl.State.run(n, bs, s), Fl.Step.ret(bs, y, Con{g, gs}), Fl.Step.next{Fl.State{d, Fl.Val.con{y, env(g)}, gs}}, q, takes.all(bs, y, g, d, gs, t)))))))

# THE CALL BESIDE GIVES y: from its start the task comes to the frame of r with y, and takes none of the frames below
def got(fs: P.Fs(), r: Nc.Beside, +bs: P.Bls(), +b: Nc.Beside, +y: Fl.Val, +d: Fl.Code, +q: Cc.Free(b), +t: Takes(bs, y, frame(r), d), l: Nc.Beside.is_like(b, r), w: Nc.Beside.gives(bs, b, y)) -> E.Up(bs, T.Beside.go(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), fs):
  match fs r:
    case Nil{} Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      got.nil(bs, Wa.St(c, e, Con{g, P.On(js, Nil{})}), g, P.On(js, Nil{}), y, d, t, Fo.value.like(bs, b, Nc.Beside{c, e, hs, g, gs, js}, y, Nil{}, q, l, w))
    case Con{+f, +rest} Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      got.low(bs, c, e, g, js, y, d, Con{f, rest}, t, {==}, Fo.value.like(bs, b, Nc.Beside{c, e, hs, g, gs, js}, y, [P.Low.frame(bs)], q, l, w))

def lost.comes(r: Nc.Beside, +bs: P.Bls(), +y: Fl.Val, +fs: P.Fs(), h: Lost(bs, y, frame(r)), k: C.Reaches(bs, T.Beside.go(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)))) -> C.Reaches(bs, T.Beside.go(r, fs), Fl.Step.wrong{}):
  match r:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      C.reaches.to(bs, T.Beside.go(Nc.Beside{c, e, hs, g, gs, js}, fs), Fl.Step.ret(bs, y, Con{g, P.On(js, fs)}), Fl.Step.wrong{}, lost.all(bs, y, g, P.On(js, fs), h), k)

def beside.good(r: Nc.Beside, +y: Fl.Val, +fs: P.Fs(), +a: {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}, h: G.Good(Nc.Beside.frames(r, fs))) -> {Ss.Call.is_good(Ss.Give.call(y, Nc.Beside.frames(r, fs))) == True{} : Bool}:
  match r:
    case Nc.Beside{_, _, _, +g, _, +js}:
      G.give.good(y, g, P.On(js, fs), a, h)

def free.of(o: T.Offer, +bs: P.Bls(), f: G.Fine(bs, o)) -> Cc.Free(T.Offer.beside(o)):
  match o:
    case T.Offer{+g, +b}:
      (+k, at) = f
      Cc.find.free(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [g]), [0n], b, at)

def gets.on(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +l: Nat, +y: Fl.Val, +m: Mine(own, bs, s, r, fs), e: Lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}),
  +g: G.Good(Nc.Beside.frames(r, fs)), +a: {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}, w: E.Up(bs, T.Beside.go(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), fs)) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es}):
  +w0 = {(%Equal.sym(Fl.Step, Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs))), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)), C.give.step(bs, y, Nc.Beside.frames(r, fs))) : E.Up(bs, T.Beside.go(r, fs), _, fs); w) : E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs))), fs)}
  +v0 = {(%Equal.sym(P.Fs(), T.Call.frames(Ss.Give.call(y, Nc.Beside.frames(r, fs))), Nc.Beside.frames(r, fs), B.give.frames(y, Nc.Beside.frames(r, fs))) : P.Over(_, fs); G.beside.over(r, fs)) : P.Over(T.Call.frames(Ss.Give.call(y, Nc.Beside.frames(r, fs))), fs)}
  (mine.on(own, bs, s, r, fs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), m, w0, v0), (Gv.suits(bs, y, Nc.Beside.frames(r, fs), beside.good(r, y, fs, a, g)), lows.on(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), id, o, r, fs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), e, w0, v0)))

def gets.if(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +l: Nat, +y: Fl.Val, +m: Mine(own, bs, s, r, fs), e: Lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}),
  +g: G.Good(Nc.Beside.frames(r, fs)), +a: {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}, like: Nc.Beside.is_like(T.Offer.beside(o), r), w: Nc.Beside.gives(bs, T.Offer.beside(o), y), +q: Cc.Free(T.Offer.beside(o)), z: Took(bs, y, frame(r))) ->
  Either<S.Task.wrong(bs, s, own), T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es})>:
  match z:
    case Inl{+h}:
      Inl{mine.wrong(own, bs, s, r, fs, m, lost.comes(r, bs, y, fs, h, Fo.value.like(bs, T.Offer.beside(o), r, y, fs, q, like, w)))}
    case Inr{Tuple{+d, +t}}:
      Inr{gets.on(bs, s, own, id, o, r, fs, es, l, y, m, e, g, a, got(fs, r, bs, T.Offer.beside(o), y, d, q, t, like, w))}

def gets.with(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +l: Nat, +y: Fl.Val, +m: Mine(own, bs, s, r, fs), e: Lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}), k: Suits(bs, o, r, fs), v: T.Said.one(bs, o, y)) ->
  Either<S.Task.wrong(bs, s, own), T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es})>:
  (f, (like, g)) = k
  (_, (w, a)) = v
  gets.if(bs, s, own, id, o, r, fs, es, l, y, m, e, g, a, like, w, free.of(o, bs, G.fine.of(bs, o, f)), takes.or(bs, y, frame(r)))

def gets.whole(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +l: Nat, +y: Fl.Val, k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), v: T.Said.one(bs, o, y)) ->
  Either<S.Task.wrong(bs, s, own), T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es})>:
  (a, (b, c)) = k
  gets.with(bs, s, own, id, o, r, fs, es, l, y, mine.of(own, bs, s, id, o, r, fs, a), lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}, c), suits.of(h, bs, id, o, r, fs, b), v)

def gets() -> S.Gets.fine():
  +bs => +s => +own => +h => +id => +o => +r => +fs => +es => +l => +y => k => v => gets.whole(bs, s, own, h, id, o, r, fs, es, l, y, k, v)
