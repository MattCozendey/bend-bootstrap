# What a task of the lanes does: it waits for the call beside, or runs it
# =======================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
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

# The entries, with what they hold
# --------------------------------

def entry.keep(e: T.Entry, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, h: T.Entry.fine(bs, s, p, e)) -> T.Entry.fine(bs, s, p, e) & E.Entry.is_low(T.Point.stay(p), e):
  match e:
    case T.Entry{+i, +o, T.Phase.self{+r}, +fs}:
      (a, (b, (c, (d, f)))) = h
      +g = {B.on.over(T.Point.stay(p), Nc.Beside.frames(r, fs), f) : P.Over(T.Point.stay(p), Nc.Beside.frames(r, fs))}
      ((a, (b, (c, (d, B.over.on(T.Point.stay(p), Nc.Beside.frames(r, fs), g))))), g)
    case T.Entry{+i, +o, T.Phase.open{}, +fs}:
      (a, f) = h
      +g = {B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, f) : P.Over(T.Point.stay(p), Con{T.Offer.frame(o), fs})}
      ((a, B.over.on(T.Point.stay(p), Con{T.Offer.frame(o), fs}, g)), g)
    case T.Entry{+i, +o, T.Phase.given{}, +fs}:
      (a, f) = h
      +g = {B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, f) : P.Over(T.Point.stay(p), Con{T.Offer.frame(o), fs})}
      ((a, B.over.on(T.Point.stay(p), Con{T.Offer.frame(o), fs}, g)), g)
    case T.Entry.closed{+f, +fs}:
      +g = {B.on.over(T.Point.stay(p), Con{f, fs}, h) : P.Over(T.Point.stay(p), Con{f, fs})}
      (B.over.on(T.Point.stay(p), Con{f, fs}, g), g)

def Kept(+n: Nat, +fs: P.Fs(), +es: List<&2, T.Entry>, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry) -> Type:
  E.Below(n, fs, es) & T.Entries.fine(es, bs, s, p, n) & T.Entry.fine(bs, s, p, e)

def kept.nil(+n: Nat, +f: Fl.Frame, +fs: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, +q: {T.Point.stay(p) == Con{f, fs} : P.Fs()}, +a: Gc.Le(n, E.Len(T.Entry.under(e))), k: T.Entry.fine(bs, s, p, e) & E.Entry.is_low(T.Point.stay(p), e)) -> Kept(n, fs, Nil{}, bs, s, p, e):
  (b, +l) = k
  ((K.le.trans(n, E.Len(T.Entry.under(e)), E.Len(fs), a, E.le.down(E.Len(T.Entry.under(e)), E.Len(fs), K.le.trans(1n+E.Len(T.Entry.under(e)), T.Entry.depth(e), 1n+E.Len(fs), E.under.depth(e), E.depth.fits(e, Con{f, fs}, (%q : E.Entry.is_low(_, e); l))))), Unit{}), (Unit{}, b))

def kept.con(+n: Nat, +f: Fl.Frame, +fs: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, +x: T.Entry, +rest: List<&2, T.Entry>, +q: {T.Point.stay(p) == Con{f, fs} : P.Fs()}, +a: Gc.Le(n, E.Len(T.Entry.under(x))),
  k: T.Entry.fine(bs, s, p, x) & E.Entry.is_low(T.Point.stay(p), x), ih: Kept(T.Entry.depth(x), fs, rest, bs, s, p, e)) -> Kept(n, fs, Con{x, rest}, bs, s, p, e):
  (b, +l) = k
  (c, (d, g)) = ih
  (E.below.con(n, f, fs, x, rest, a, (%q : E.Entry.is_low(_, x); l), c), ((a, (b, d)), g))

def kept(es: List<&2, T.Entry>, +n: Nat, +f: Fl.Frame, +fs: P.Fs(), +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, +q: {T.Point.stay(p) == Con{f, fs} : P.Fs()}, h: T.Entries.fine(List.append(&2, T.Entry, es, [e]), bs, s, p, n)) -> Kept(n, fs, es, bs, s, p, e):
  match es:
    case Nil{}:
      (a, (b, _)) = h
      kept.nil(n, f, fs, bs, s, p, e, q, a, entry.keep(e, bs, s, p, b))
    case Con{+x, +rest}:
      (a, (b, c)) = h
      kept.con(n, f, fs, bs, s, p, e, x, rest, q, a, entry.keep(x, bs, s, p, b), kept(rest, T.Entry.depth(x), f, fs, bs, s, p, e, q, c))

# The way from the frame of the offer to the call beside
# ------------------------------------------------------

def above.pred(n: Nat, +bs: P.Bls(), s: Fl.Step, +fs: P.Fs(), a: Ss.Above(1n+n, bs, s, fs)) -> Ss.Above(n, bs, s, fs):
  match n s:
    case 0n Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (o, _) = a
      o
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (o, r) = a
      (o, above.pred(m, bs, Fl.State.step(bs, Fl.State{c, e, gs}), fs, r))
    case 0n Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.done{v}, fs), a)
    case 0n Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.stuck{}, fs), a)
    case 0n Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.wrong{}, fs), a)
    case 1n+(+m) Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(1n+m, bs, Fl.Step.done{v}, fs), a)
    case 1n+(+m) Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(1n+m, bs, Fl.Step.stuck{}, fs), a)
    case 1n+(+m) Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(1n+m, bs, Fl.Step.wrong{}, fs), a)

def above.less(n: Nat, +bs: P.Bls(), +s: Fl.Step, +fs: P.Fs(), a: Ss.Above(n, bs, s, fs)) -> Ss.Above(Nat.sub(n, 1n), bs, s, fs):
  match n:
    case 0n:
      a
    case 1n+(+m):
      %Equal.sym(Nat, Nat.sub(m, 0n), m, B.sub.zero(m)) : Ss.Above(_, bs, s, fs)
      above.pred(m, bs, s, fs, a)

def goes.up(+n: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.State, +fs: P.Fs(), +g: Fg.Goes(n, bs, s, t), +z: Ss.Above(0n, bs, s, fs)) -> E.Up(bs, s, Fl.Step.next{t}, fs):
  (n, (B.path.run(n, bs, s, t, W.path(n, bs, s, t, g)), above.less(n, bs, s, fs, B.path.down(s, n, bs, t, fs, W.path(n, bs, s, t, g), z))))

# a frame that takes its value leaves the others as they are
def start.zero(ok: Bool, +n: Nat, +bs: P.Bls(), +c: Fl.Code, +vs: Fl.Val, +fs: P.Fs(), +t: Fl.State, g: Fg.Goes(n, bs, Fl.Step.start(ok, c, vs, fs), t)) -> Ss.Above(0n, bs, Fl.Step.start(ok, c, vs, fs), fs):
  match ok:
    case True{}:
      (Nil{}, {==})
    case False{}:
      Fg.goes.not(Empty, n, bs, t, g)

def enter.zero(b: Maybe<&2, Fl.Block>, +n: Nat, +bs: P.Bls(), +vs: Fl.Val, +fs: P.Fs(), +t: Fl.State, g: Fg.Goes(n, bs, Fl.Step.enter(b, Fl.Way.frame{}, vs, fs), t)) -> Ss.Above(0n, bs, Fl.Step.enter(b, Fl.Way.frame{}, vs, fs), fs):
  match b:
    case Some{Fl.Block{_, +w, +k, +c}}:
      start.zero(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(k, Fl.Val.length(vs)), n, bs, c, vs, fs, t, g)
    case None{}:
      Fg.goes.not(Empty, n, bs, t, g)

def ret.zero(f: Fl.Frame, +n: Nat, +bs: P.Bls(), +x: Fl.Val, +fs: P.Fs(), +t: Fl.State, g: Fg.Goes(n, bs, Fl.Step.ret(bs, x, Con{f, fs}), t)) -> Ss.Above(0n, bs, Fl.Step.ret(bs, x, Con{f, fs}), fs):
  match f:
    case Fl.Frame{+h, +vs}:
      enter.zero(Fl.Block.find(bs, h), n, bs, Fl.Val.con{x, vs}, fs, t, g)

# the start of the call c, and the way from there to the call beside r
def Way(+bs: P.Bls(), +c: Ss.Call, +r: Nc.Beside, +fs: P.Fs()) -> Data:
  Gc.And(Ss.Above(0n, bs, Ss.Call.step(bs, c), fs), E.Up(bs, Ss.Call.step(bs, c), T.Beside.go(r, fs), fs))

def way.with(+bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +r: Nc.Beside, +fs: P.Fs(), w: W.Way(bs, Fl.Step.ret(bs, x, Con{f, fs}), W.Start(r, fs))) -> Way(bs, Ss.Give.call(x, Con{f, fs}), r, fs):
  (+n, +g) = w
  %Equal.sym(Fl.Step, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Fl.Step.ret(bs, x, Con{f, fs}), C.give.step(bs, x, Con{f, fs})) : Gc.And(Ss.Above(0n, bs, _, fs), E.Up(bs, _, T.Beside.go(r, fs), fs))
  %Equal.sym(Fl.Step, T.Beside.go(r, fs), Fl.Step.next{W.Start(r, fs)}, W.start.go(r, fs)) : Gc.And(Ss.Above(0n, bs, Fl.Step.ret(bs, x, Con{f, fs}), fs), E.Up(bs, Fl.Step.ret(bs, x, Con{f, fs}), _, fs))
  (ret.zero(f, n, bs, x, fs, W.Start(r, fs), g), goes.up(n, bs, Fl.Step.ret(bs, x, Con{f, fs}), W.Start(r, fs), fs, g, ret.zero(f, n, bs, x, fs, W.Start(r, fs), g)))

def way(+k: Nat, +bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +r: Nc.Beside, +fs: P.Fs(), +at: {Nc.Frame.beside(k, bs, [0n], f, x) == Some{r} : W.MB()}) -> Way(bs, Ss.Give.call(x, Con{f, fs}), r, fs):
  way.with(bs, f, x, r, fs, W.beside.goes(k, bs, [0n], f, x, r, fs, at))

# The law of the fork, for the frame of an offer that got x
# ---------------------------------------------------------

def hole.at(i: Nat, +vs: Fl.Val, +h: Fl.Val, +x: Fl.Val, n: {Nc.Holes.has([0n], i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{h, vs}, i) == Fl.Val.at(Fl.Val.con{x, vs}, i) : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Fl.Val.at(Fl.Val.con{h, vs}, 0n) == Fl.Val.at(Fl.Val.con{x, vs}, 0n) : Maybe<&2, Fl.Val>}, n)
    case 1n+_:
      {==}

def forked(+k: Nat, +bs: P.Bls(), +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +at: {Nc.Frame.beside(k, bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}) == Some{b} : W.MB()}) -> Cc.Ends(k, bs, [0n], b, g, vs, x):
  Fo.needs.ends(Nc.Beside.is_one(bs, b), k, bs, [0n], g, vs, Fl.Val.opq{}, b, vs, x, ({==}, +i => n => hole.at(i, vs, Fl.Val.opq{}, x, n)), Cc.found.needs(bs, k, [0n], g, vs, Fl.Val.opq{}, b, at))

# The own work of a task that comes to the call beside
# ----------------------------------------------------

def call.first(c: Ss.Call) -> Fl.Val:
  match c:
    case Ss.Call.block{_, _, Fl.Val.con{x, _}, _}:
      x
    case _:
      Fl.Val.nil{}

def enter.first(o: T.Offer, +fs: P.Fs()) -> {call.first(T.Offer.enter(o, fs)) == Fl.Val.opq{} : Fl.Val}:
  match o:
    case T.Offer{Fl.Frame{_, _}, _}:
      {==}

def enter.frames(o: T.Offer, +fs: P.Fs()) -> {T.Call.frames(T.Offer.enter(o, fs)) == Con{T.Offer.frame(o), fs} : P.Fs()}:
  match o:
    case T.Offer{Fl.Frame{_, _}, _}:
      {==}

def point.eq(+c: Ss.Call, +d: Ss.Call, q: {T.Point.call{c} == T.Point.call{d} : T.Point}) -> {c == d : Ss.Call}:
  Equal.cong(T.Point, Ss.Call, z => Bl.point.call(z, c), T.Point.call{c}, T.Point.call{d}, q)

# the own work is not at its first call when it has an offer
def not.enter(-X: Type, +o: T.Offer, +gs: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs)), +q: {Ss.Give.call(x, Con{f, fs}) == T.Offer.enter(o, gs) : Ss.Call}) -> X:
  +e = {Equal.trans(P.Fs(), Con{f, fs}, T.Call.frames(Ss.Give.call(x, Con{f, fs})), Con{T.Offer.frame(o), gs}, Equal.sym(P.Fs(), T.Call.frames(Ss.Give.call(x, Con{f, fs})), Con{f, fs}, B.give.frames(x, Con{f, fs})),
    (%Equal.sym(Ss.Call, Ss.Give.call(x, Con{f, fs}), T.Offer.enter(o, gs), q) : {T.Call.frames(_) == Con{T.Offer.frame(o), gs} : P.Fs()}; enter.frames(o, gs))) : {Con{f, fs} == Con{T.Offer.frame(o), gs} : P.Fs()}}
  +t = {Equal.cong(P.Fs(), P.Fs(), z => Lp.rest(z), Con{f, fs}, Con{T.Offer.frame(o), gs}, e) : {fs == gs : P.Fs()}}
  E.no.longer(X, E.Len(gs), K.le.trans(1n+E.Len(gs), E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(gs), E.beside.len(T.Offer.beside(o), gs), (%t : Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(_)); n)))

def own.waits.with(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +id: Nat, +o1: T.Offer, +r: Nc.Beside, a: T.Offer.comes(bs, o), c: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Nc.Beside.frames(T.Offer.beside(o), gs)),
  w: Way(bs, Ss.Give.call(x, Con{f, fs}), r, fs), +v: P.Over(fs, Nc.Beside.frames(T.Offer.beside(o), gs))) -> G.OwnIn(bs, o, gs, T.Point.waits{id, o1, r, fs}):
  (z, u) = w
  (a, Inr{(E.self.on(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), T.Beside.go(r, fs), Nc.Beside.frames(T.Offer.beside(o), gs), c, E.zero.down(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), fs, Nc.Beside.frames(T.Offer.beside(o), gs), z, v),
    E.up.down(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), T.Beside.go(r, fs), fs, Nc.Beside.frames(T.Offer.beside(o), gs), u, v)), B.over.on(fs, Nc.Beside.frames(T.Offer.beside(o), gs), v))})

def own.waits.if(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +id: Nat, +o1: T.Offer, +r: Nc.Beside, a: T.Offer.comes(bs, o), +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs)), +w: Way(bs, Ss.Give.call(x, Con{f, fs}), r, fs),
  e: Either<{T.Point.call{Ss.Give.call(x, Con{f, fs})} == T.Point.call{T.Offer.enter(o, gs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Nc.Beside.frames(T.Offer.beside(o), gs)) &
    T.On(T.Call.frames(Ss.Give.call(x, Con{f, fs})), Nc.Beside.frames(T.Offer.beside(o), gs))>) -> G.OwnIn(bs, o, gs, T.Point.waits{id, o1, r, fs}):
  match e:
    case Inl{+q}:
      not.enter(G.OwnIn(bs, o, gs, T.Point.waits{id, o1, r, fs}), o, gs, f, fs, x, n, point.eq(Ss.Give.call(x, Con{f, fs}), T.Offer.enter(o, gs), q))
    case Inr{Tuple{c, l}}:
      +v = {E.over.drop(f, fs, Nc.Beside.frames(T.Offer.beside(o), gs), (%B.give.frames(x, Con{f, fs}) : P.Over(_, Nc.Beside.frames(T.Offer.beside(o), gs)); B.on.over(T.Call.frames(Ss.Give.call(x, Con{f, fs})), Nc.Beside.frames(T.Offer.beside(o), gs), l)), n) : P.Over(fs, Nc.Beside.frames(T.Offer.beside(o), gs))}
      own.waits.with(bs, o, gs, f, fs, x, id, o1, r, a, c, w, v)

def own.waits.some(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +id: Nat, +o1: T.Offer, +r: Nc.Beside, +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs)), +w: Way(bs, Ss.Give.call(x, Con{f, fs}), r, fs),
  k: Bl.Works(bs, o, gs, T.Point.call{Ss.Give.call(x, Con{f, fs})})) -> G.OwnIn(bs, o, gs, T.Point.waits{id, o1, r, fs}):
  (a, e) = k
  own.waits.if(bs, o, gs, f, fs, x, id, o1, r, a, n, w, e)

def own.waits(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +f: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +id: Nat, +o1: T.Offer, +r: Nc.Beside, +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +w: Way(bs, Ss.Give.call(x, Con{f, fs}), r, fs), k: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{f, fs})})) ->
  T.Task.comes(bs, s, own, T.Point.waits{id, o1, r, fs}):
  match own:
    case None{}:
      (_, u) = w
      Cc.chain(bs, s, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), T.Beside.go(r, fs), k, G.up.comes(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), T.Beside.go(r, fs), fs, u))
    case Some{T.Own{_, +o, +gs}}:
      Inr{own.waits.some(bs, o, gs, f, fs, x, id, o1, r, n, w, Bl.works(bs, o, gs, T.Point.call{Ss.Give.call(x, Con{f, fs})}, +q => Bl.under.not(bs, o, gs, x, f, fs, n, q), k))}

# The program is wrong before it comes to the call beside
def own.wrong.if(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs)), h: C.Reaches(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Fl.Step.wrong{}),
  e: Either<{T.Point.call{Ss.Give.call(x, Con{f, fs})} == T.Point.call{T.Offer.enter(o, gs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Nc.Beside.frames(T.Offer.beside(o), gs)) &
    T.On(T.Call.frames(Ss.Give.call(x, Con{f, fs})), Nc.Beside.frames(T.Offer.beside(o), gs))>) -> T.Comes(bs, T.Beside.go(T.Offer.beside(o), gs), Fl.Step.wrong{}):
  match e:
    case Inl{+q}:
      not.enter(T.Comes(bs, T.Beside.go(T.Offer.beside(o), gs), Fl.Step.wrong{}), o, gs, f, fs, x, n, point.eq(Ss.Give.call(x, Con{f, fs}), T.Offer.enter(o, gs), q))
    case Inr{Tuple{c, _}}:
      Cc.chain(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Fl.Step.wrong{}, B.above.comes(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Nc.Beside.frames(T.Offer.beside(o), gs), c), h)

def own.wrong.some(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs)), h: C.Reaches(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Fl.Step.wrong{}),
  k: Bl.Works(bs, o, gs, T.Point.call{Ss.Give.call(x, Con{f, fs})})) -> T.Comes(bs, T.Beside.go(T.Offer.beside(o), gs), Fl.Step.wrong{}):
  (_, e) = k
  own.wrong.if(bs, o, gs, f, fs, x, n, h, e)

def own.wrong(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +f: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +n: Gc.Le(T.Own.depth(own), E.Len(fs)), h: C.Reaches(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Fl.Step.wrong{}), k: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{f, fs})})) -> S.Task.wrong(bs, s, own):
  match own:
    case None{}:
      Cc.chain(bs, s, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), Fl.Step.wrong{}, k, h)
    case Some{T.Own{_, +o, +gs}}:
      own.wrong.some(bs, o, gs, f, fs, x, n, h, Bl.works(bs, o, gs, T.Point.call{Ss.Give.call(x, Con{f, fs})}, +q => Bl.under.not(bs, o, gs, x, f, fs, n, q), k))

# THE FRAME OF AN OFFER GOT ITS VALUE
# -----------------------------------

def suits(h: T.Hand, +bs: P.Bls(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), a: {S.Hand.is_away(h) == True{} : Bool}, k: T.Offer.comes(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & G.Good(Nc.Beside.frames(r, fs))) -> T.Point.suits(bs, T.Point.waits{id, o, r, fs}, h):
  match h:
    case T.Hand.runs{_}:
      K.ff(Empty, a)
    case T.Hand.parks{}:
      k
    case T.Hand.leaves{_}:
      k
    case T.Hand.left{}:
      k

def Waiting(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +fs: P.Fs(), +es: List<&2, T.Entry>, +p: T.Phase, +d: Ss.Call, +x: Fl.Val) -> Type:
  Sigma<Nc.Beside, r => T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, T.Entries.less(List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}]), id)}) &
    T.Comes.above(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)) & T.On(T.Call.frames(d), Nc.Beside.frames(r, fs)) &
      Sigma<Nat, k => {Nc.Frame.beside(k, bs, [0n], T.Offer.frame(o), x) == Some{r} : W.MB()}>>

def waits.entries(+bs: P.Bls(), +s: Fl.Step, +n: Nat, +f: Fl.Frame, +x: Fl.Val, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +p: T.Phase, w: Way(bs, Ss.Give.call(x, Con{f, fs}), r, fs), l: S.Entries.low(es, fs),
  h: T.Entries.fine(es, bs, s, T.Point.call{Ss.Give.call(x, Con{f, fs})}, n)) -> T.Entries.fine(T.Entries.less(List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}]), id), bs, s, T.Point.waits{id, o, r, fs}, n):
  (z, u) = w
  %Equal.sym(List<&2, T.Entry>, T.Entries.less(List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}]), id), T.Entries.less(es, id), E.less.last(es, id, o, p, fs)) : T.Entries.fine(_, bs, s, T.Point.waits{id, o, r, fs}, n)
  E.less.fine(es, n, bs, s, T.Point.waits{id, o, r, fs}, id, E.entries.on(es, n, bs, s, T.Point.call{Ss.Give.call(x, Con{f, fs})}, T.Point.waits{id, o, r, fs}, fs, h, l, z, u, E.over.refl(fs)))

def waits.is(+k: Nat, +bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +away: {S.Hand.is_away(h) == True{} : Bool},
  +found: {Nc.Frame.beside(k, bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}) == Some{b} : W.MB()}, +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})), d), +good: T.Call.suits(bs, d),
  own0: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})}), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), l: S.Entries.low(es, fs), e: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})}, T.Own.depth(own)),
  +r: Nc.Beside, +at: {Nc.Frame.beside(k, bs, [0n], Fl.Frame{g, vs}, x) == Some{r} : W.MB()}, like: Nc.Beside.is_like(b, r), +way0: G.In(bs, r, fs, d)) -> Waiting(bs, s, own, h, id, T.Offer{Fl.Frame{g, vs}, b}, fs, es, p, d, x):
  (+up, +ov) = way0
  (r, ((own.waits(own, bs, s, Fl.Frame{g, vs}, fs, x, id, T.Offer{Fl.Frame{g, vs}, b}, r, n, way(k, bs, Fl.Frame{g, vs}, x, r, fs, at), own0),
      (suits(h, bs, id, T.Offer{Fl.Frame{g, vs}, b}, r, fs, away, ((k, found), (like, G.good.over(T.Call.frames(d), Nc.Beside.frames(r, fs), G.good.frames(d, K.p2.fst({Ss.Call.is_good(d) == True{} : Bool}, T.There(bs, d), good)), ov)))),
        waits.entries(bs, T.Task.start(bs, s, own), T.Own.depth(own), Fl.Frame{g, vs}, x, id, T.Offer{Fl.Frame{g, vs}, b}, r, fs, es, p, way(k, bs, Fl.Frame{g, vs}, x, r, fs, at), l, e))),
    (E.up.to(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs), up), (B.over.on(T.Call.frames(d), Nc.Beside.frames(r, fs), ov), (k, at)))))

def waits.or(+k: Nat, +bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +away: {S.Hand.is_away(h) == True{} : Bool},
  +found: {Nc.Frame.beside(k, bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}) == Some{b} : W.MB()}, +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})), d), +good: T.Call.suits(bs, d),
  own0: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})}), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), l: S.Entries.low(es, fs), e: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})}, T.Own.depth(own)),
  w: Cc.Ends(k, bs, [0n], b, g, vs, x)) -> Either<S.Task.wrong(bs, s, own), Waiting(bs, s, own, h, id, T.Offer{Fl.Frame{g, vs}, b}, fs, es, p, d, x)>:
  match w:
    case Inl{Tuple{_, run}}:
      Inl{own.wrong(own, bs, s, Fl.Frame{g, vs}, fs, x, n, C.reaches.from(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})), Fl.Step.ret(bs, x, Con{Fl.Frame{g, vs}, fs}), Fl.Step.wrong{}, C.give.step(bs, x, Con{Fl.Frame{g, vs}, fs}), run(fs)), own0)}
    case Inr{Tuple{+r, Tuple{+at, Tuple{like, _}}}}:
      Inr{waits.is(k, bs, s, own, g, vs, b, x, fs, es, id, p, i, u, d, h, away, found, hop, good, own0, n, l, e, r, at, like, G.in.of(bs, r, fs, u, d, G.inside(k, bs, Fl.Frame{g, vs}, x, r, fs, i, u, d, at, hop)))}

def waits.kept(o: T.Offer, +bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +away: {S.Hand.is_away(h) == True{} : Bool},
  +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{T.Offer.frame(o), fs})), d), +good: T.Call.suits(bs, d), a: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}), f: G.Fine(bs, o),
  b: E.Below(T.Own.depth(own), fs, es), e: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, T.Own.depth(own))) -> Either<S.Task.wrong(bs, s, own), Waiting(bs, s, own, h, id, o, fs, es, p, d, x)>:
  match o:
    case T.Offer{Fl.Frame{+g, +vs}, +b0}:
      (+k, +found) = f
      (+n, l) = b
      waits.or(k, bs, s, own, g, vs, b0, x, fs, es, id, p, i, u, d, h, away, found, hop, good, a, n, l, e, forked(k, bs, g, vs, b0, x, found))

def waits.with(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +cm: G.Fine(bs, o), +away: {S.Hand.is_away(h) == True{} : Bool},
  +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{T.Offer.frame(o), fs})), d), +good: T.Call.suits(bs, d), a: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}),
  k: Kept(T.Own.depth(own), fs, es, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, T.Entry{id, o, p, fs})) -> Either<S.Task.wrong(bs, s, own), Waiting(bs, s, own, h, id, o, fs, es, p, d, x)>:
  (b, (e, _)) = k
  waits.kept(o, bs, s, own, x, fs, es, id, p, i, u, d, h, away, hop, good, a, cm, b, e)

def waits.whole(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +cm: G.Fine(bs, o), +away: {S.Hand.is_away(h) == True{} : Bool},
  k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}])}),
  +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{T.Offer.frame(o), fs})), d), +good: T.Call.suits(bs, d)) -> Either<S.Task.wrong(bs, s, own), Waiting(bs, s, own, h, id, o, fs, es, p, d, x)>:
  (a, (_, b)) = k
  waits.with(bs, s, own, x, fs, es, id, o, p, i, u, d, h, cm, away, hop, good, a, kept(es, T.Own.depth(own), T.Offer.frame(o), fs, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, T.Entry{id, o, p, fs}, B.give.frames(x, Con{T.Offer.frame(o), fs}), b))

def waits() -> S.Waits.fine():
  +bs => +s => +own => +l => +x => +fs => +es => +id => +o => +p => +i => +u => +d => +h => w => +away => +cm => k => hop => +good =>
    waits.whole(bs, s, own, l, x, fs, es, id, o, p, i, u, d, h, G.fine.of(bs, o, cm), away, k, G.jump.of(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d, hop), good)
