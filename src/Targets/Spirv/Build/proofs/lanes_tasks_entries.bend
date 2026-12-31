# What a task of the lanes does: its offers
# =========================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B

def Len(fs: P.Fs()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# as S.Comes.above, to use it more than once
def Up(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +fs: P.Fs()) -> Data:
  Hp.Ex(Nat, n => Gc.And({Fl.State.run(n, bs, s) == t : Fl.Step}, Ss.Above(Nat.sub(n, 1n), bs, s, fs)))

def up.of(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +fs: P.Fs(), a: T.Comes.above(bs, s, t, fs)) -> Up(bs, s, t, fs):
  (+n, (q, b)) = a
  (n, (q, b))

def up.to(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +fs: P.Fs(), a: Up(bs, s, t, fs)) -> T.Comes.above(bs, s, t, fs):
  (+n, (q, b)) = a
  (n, (q, b))

# Lengths
# -------

def over.len(+gs: P.Fs(), +fs: P.Fs(), o: P.Over(gs, fs)) -> Gc.Le(Len(fs), Len(gs)):
  (+js, +q) = o
  %Equal.sym(P.Fs(), gs, P.On(js, fs), q) : Gc.Le(Len(fs), Len(_))
  %Equal.sym(Nat, Len(P.On(js, fs)), Nat.add(Len(js), Len(fs)), K.len.app(Fl.Frame, js, fs)) : Gc.Le(Len(fs), _)
  K.le.right(Len(js), Len(fs))

def no.longer(-G: Type, +n: Nat, h: Gc.Le(1n+n, n)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(n, n), False{}, Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)), K.lt.ne(n, n, K.le.lt(n, n, h))))

def drop.if(js: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +xs: P.Fs(), +q: {Con{f, fs} == P.On(js, xs) : P.Fs()}, h: Gc.Le(Len(xs), Len(fs))) -> P.Over(fs, xs):
  match js:
    case Nil{}:
      no.longer(P.Over(fs, xs), Len(fs), (%Equal.sym(P.Fs(), Con{f, fs}, xs, q) : Gc.Le(Len(_), Len(fs)); h))
    case Con{+j, +rest}:
      (rest, Equal.cong(P.Fs(), P.Fs(), z => Lp.rest(z), Con{f, fs}, Con{j, P.On(rest, xs)}, q))

# frames that are no more than fs are among them
def over.drop(+f: Fl.Frame, +fs: P.Fs(), +xs: P.Fs(), o: P.Over(Con{f, fs}, xs), h: Gc.Le(Len(xs), Len(fs))) -> P.Over(fs, xs):
  (+js, +q) = o
  drop.if(js, f, fs, xs, q, h)

def over.trans(+gs: P.Fs(), +hs: P.Fs(), +fs: P.Fs(), a: P.Over(gs, hs), b: P.Over(hs, fs)) -> P.Over(gs, fs):
  (+js, +q) = b
  P.over.down(gs, hs, js, fs, q, a)

def over.refl(+fs: P.Fs()) -> P.Over(fs, fs):
  (Nil{}, {==})

# The frames of an entry
# ----------------------

# the frames that an entry needs
def Entry.held(e: T.Entry) -> P.Fs():
  match e:
    case T.Entry{_, _, T.Phase.self{r}, gs}:
      Nc.Beside.frames(r, gs)
    case T.Entry{_, o, T.Phase.open{}, gs}:
      Con{T.Offer.frame(o), gs}
    case T.Entry{_, o, T.Phase.given{}, gs}:
      Con{T.Offer.frame(o), gs}
    case T.Entry.closed{f, gs}:
      Con{f, gs}

def Entry.is_low(+fs: P.Fs(), +e: T.Entry) -> Data:
  P.Over(fs, Entry.held(e))

def low.to(e: T.Entry, +fs: P.Fs(), o: Entry.is_low(fs, e)) -> S.Entry.low(fs, e):
  match e:
    case T.Entry{+i, +o1, T.Phase.self{+r}, +gs}:
      B.over.on(fs, Nc.Beside.frames(r, gs), o)
    case T.Entry{+i, +o1, T.Phase.open{}, +gs}:
      B.over.on(fs, Con{T.Offer.frame(o1), gs}, o)
    case T.Entry{+i, +o1, T.Phase.given{}, +gs}:
      B.over.on(fs, Con{T.Offer.frame(o1), gs}, o)
    case T.Entry.closed{+f, +gs}:
      B.over.on(fs, Con{f, gs}, o)

def low.of(e: T.Entry, +fs: P.Fs(), o: S.Entry.low(fs, e)) -> Entry.is_low(fs, e):
  match e:
    case T.Entry{+i, +o1, T.Phase.self{+r}, +gs}:
      B.on.over(fs, Nc.Beside.frames(r, gs), o)
    case T.Entry{+i, +o1, T.Phase.open{}, +gs}:
      B.on.over(fs, Con{T.Offer.frame(o1), gs}, o)
    case T.Entry{+i, +o1, T.Phase.given{}, +gs}:
      B.on.over(fs, Con{T.Offer.frame(o1), gs}, o)
    case T.Entry.closed{+f, +gs}:
      B.on.over(fs, Con{f, gs}, o)

def held.len(e: T.Entry) -> {Len(Entry.held(e)) == T.Entry.depth(e) : Nat}:
  match e:
    case T.Entry{+i, +o1, T.Phase.self{+r}, +gs}:
      {==}
    case T.Entry{+i, +o1, T.Phase.open{}, +gs}:
      {==}
    case T.Entry{+i, +o1, T.Phase.given{}, +gs}:
      {==}
    case T.Entry.closed{+f, +gs}:
      {==}

def beside.len(r: Nc.Beside, +fs: P.Fs()) -> Gc.Le(1n+Len(fs), Len(Nc.Beside.frames(r, fs))):
  match r:
    case Nc.Beside{_, _, _, +g, _, +js}:
      %Equal.sym(Nat, Len(P.On(js, fs)), Nat.add(Len(js), Len(fs)), K.len.app(Fl.Frame, js, fs)) : Gc.Le(1n+Len(fs), 1n+_)
      K.le.both(Len(fs), Nat.add(Len(js), Len(fs)), K.le.right(Len(js), Len(fs)))

def under.depth(e: T.Entry) -> Gc.Le(1n+Len(T.Entry.under(e)), T.Entry.depth(e)):
  match e:
    case T.Entry{+i, +o1, T.Phase.self{+r}, +gs}:
      beside.len(r, gs)
    case T.Entry{+i, +o1, T.Phase.open{}, +gs}:
      K.le.refl(1n+Len(gs))
    case T.Entry{+i, +o1, T.Phase.given{}, +gs}:
      K.le.refl(1n+Len(gs))
    case T.Entry.closed{+f, +gs}:
      K.le.refl(1n+Len(gs))

def le.down(a: Nat, b: Nat, h: Gc.Le(1n+a, 1n+b)) -> Gc.Le(a, b):
  h

def le.pred(+a: Nat, +b: Nat, h: Gc.Le(1n+a, b)) -> Gc.Le(a, b):
  K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)

# An entry when the task goes on
# ------------------------------

# the way from the start of a call that a task runs itself
def self.on(+bs: P.Bls(), +s: Fl.Step, +m: Fl.Step, +t: Fl.Step, +gs: P.Fs(), a: T.Comes.above(bs, s, m, gs), +z: Ss.Above(0n, bs, m, gs), b: Up(bs, m, t, gs)) -> T.Comes.above(bs, s, t, gs):
  B.chain(bs, s, m, t, gs, a, z, up.to(bs, m, t, gs, b))

def up.down(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +hs: P.Fs(), +fs: P.Fs(), a: Up(bs, s, t, hs), o: P.Over(hs, fs)) -> Up(bs, s, t, fs):
  (+n, (q, b)) = a
  (+js, +e) = o
  (n, (q, P.above.down(Nat.sub(n, 1n), bs, s, hs, js, fs, e, b)))

def zero.down(+bs: P.Bls(), +m: Fl.Step, +hs: P.Fs(), +fs: P.Fs(), z: Ss.Above(0n, bs, m, hs), o: P.Over(hs, fs)) -> Ss.Above(0n, bs, m, fs):
  (+js, +e) = o
  P.above.down(0n, bs, m, hs, js, fs, e, z)

# The task goes from the point p to the point q and takes none of the frames ws on its way, and the entry waits for frames among ws
def entry.on(e: T.Entry, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +q: T.Point, +ws: P.Fs(), h: T.Entry.fine(bs, s, p, e), +l: Entry.is_low(ws, e),
  +z: Ss.Above(0n, bs, T.Point.step(bs, p), ws), +w: Up(bs, T.Point.step(bs, p), T.Point.step(bs, q), ws), +v: P.Over(T.Point.stay(q), ws)) -> T.Entry.fine(bs, s, q, e):
  match e:
    case T.Entry{+i, +o, T.Phase.self{+r}, +fs}:
      (a, (b, (c, (d, _)))) = h
      +gs = Nc.Beside.frames(r, fs)
      (a, (b, (c, (self.on(bs, T.Beside.go(r, fs), T.Point.step(bs, p), T.Point.step(bs, q), gs, d, zero.down(bs, T.Point.step(bs, p), ws, gs, z, l), up.down(bs, T.Point.step(bs, p), T.Point.step(bs, q), ws, gs, w, l)),
        B.over.on(T.Point.stay(q), gs, over.trans(T.Point.stay(q), ws, gs, v, l))))))
    case T.Entry{+i, +o, T.Phase.open{}, +fs}:
      (a, _) = h
      (a, B.over.on(T.Point.stay(q), Con{T.Offer.frame(o), fs}, over.trans(T.Point.stay(q), ws, Con{T.Offer.frame(o), fs}, v, l)))
    case T.Entry{+i, +o, T.Phase.given{}, +fs}:
      (a, _) = h
      (a, B.over.on(T.Point.stay(q), Con{T.Offer.frame(o), fs}, over.trans(T.Point.stay(q), ws, Con{T.Offer.frame(o), fs}, v, l)))
    case T.Entry.closed{+f, +fs}:
      B.over.on(T.Point.stay(q), Con{f, fs}, over.trans(T.Point.stay(q), ws, Con{f, fs}, v, l))

def entries.on(es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +q: T.Point, +ws: P.Fs(), h: T.Entries.fine(es, bs, s, p, n), l: S.Entries.low(es, ws),
  +z: Ss.Above(0n, bs, T.Point.step(bs, p), ws), +w: Up(bs, T.Point.step(bs, p), T.Point.step(bs, q), ws), +v: P.Over(T.Point.stay(q), ws)) -> T.Entries.fine(es, bs, s, q, n):
  match es:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      (a, (b, c)) = h
      (l0, l1) = l
      (a, (entry.on(e, bs, s, p, q, ws, b, low.of(e, ws, l0), z, w, v), entries.on(rest, T.Entry.depth(e), bs, s, p, q, ws, c, l1, z, w, v)))

# All entries but the last one
# ----------------------------

# an entry holds frames of the task
def entry.held(e: T.Entry, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, h: T.Entry.fine(bs, s, p, e)) -> Entry.is_low(T.Point.stay(p), e):
  match e:
    case T.Entry{+i, +o, T.Phase.self{+r}, +fs}:
      (_, (_, (_, (_, a)))) = h
      B.on.over(T.Point.stay(p), Nc.Beside.frames(r, fs), a)
    case T.Entry{+i, +o, T.Phase.open{}, +fs}:
      (_, a) = h
      B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, a)
    case T.Entry{+i, +o, T.Phase.given{}, +fs}:
      (_, a) = h
      B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, a)
    case T.Entry.closed{+f, +fs}:
      B.on.over(T.Point.stay(p), Con{f, fs}, h)

def depth.fits(+e: T.Entry, +gs: P.Fs(), l: Entry.is_low(gs, e)) -> Gc.Le(T.Entry.depth(e), Len(gs)):
  %held.len(e) : Gc.Le(_, Len(gs))
  over.len(gs, Entry.held(e), l)

# before the last entry e there are at most the frames below f
def Below(+n: Nat, +fs: P.Fs(), +es: List<&2, T.Entry>) -> Type:
  Gc.Le(n, Len(fs)) & S.Entries.low(es, fs)

def below.con(+n: Nat, +f: Fl.Frame, +fs: P.Fs(), +e: T.Entry, +rest: List<&2, T.Entry>, a: Gc.Le(n, Len(T.Entry.under(e))), l: Entry.is_low(Con{f, fs}, e), ih: Below(T.Entry.depth(e), fs, rest)) -> Below(n, fs, Con{e, rest}):
  (+d, r) = ih
  (K.le.trans(n, Len(T.Entry.under(e)), Len(fs), a, K.le.trans(Len(T.Entry.under(e)), T.Entry.depth(e), Len(fs), le.pred(Len(T.Entry.under(e)), T.Entry.depth(e), under.depth(e)), d)),
    (low.to(e, fs, over.drop(f, fs, Entry.held(e), l, (%Equal.sym(Nat, Len(Entry.held(e)), T.Entry.depth(e), held.len(e)) : Gc.Le(_, Len(fs)); d))), r))

def below(es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +f: Fl.Frame, +fs: P.Fs(), +e: T.Entry, +q: {T.Point.stay(p) == Con{f, fs} : P.Fs()}, h: T.Entries.fine(List.append(&2, T.Entry, es, [e]), bs, s, p, n)) -> Below(n, fs, es):
  match es:
    case Nil{}:
      (a, (b, _)) = h
      (K.le.trans(n, Len(T.Entry.under(e)), Len(fs), a, le.down(Len(T.Entry.under(e)), Len(fs), K.le.trans(1n+Len(T.Entry.under(e)), T.Entry.depth(e), 1n+Len(fs), under.depth(e), depth.fits(e, Con{f, fs}, (%q : Entry.is_low(_, e); entry.held(e, bs, s, p, b)))))), Unit{})
    case Con{+x, +rest}:
      (a, (b, c)) = h
      below.con(n, f, fs, x, rest, a, (%q : Entry.is_low(_, x); entry.held(x, bs, s, p, b)), below(rest, T.Entry.depth(x), bs, s, p, f, fs, e, q, c))

def last.con(+n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, +x: T.Entry, +rest: List<&2, T.Entry>, a: Gc.Le(n, Len(T.Entry.under(x))), b: T.Entry.fine(bs, s, p, x), ih: T.Entries.fine(rest, bs, s, p, T.Entry.depth(x)) & T.Entry.fine(bs, s, p, e)) ->
  T.Entries.fine(Con{x, rest}, bs, s, p, n) & T.Entry.fine(bs, s, p, e):
  (c, d) = ih
  ((a, (b, c)), d)

# the last one, and the others
def last(es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, h: T.Entries.fine(List.append(&2, T.Entry, es, [e]), bs, s, p, n)) -> T.Entries.fine(es, bs, s, p, n) & T.Entry.fine(bs, s, p, e):
  match es:
    case Nil{}:
      (_, (b, _)) = h
      (Unit{}, b)
    case Con{+x, +rest}:
      (a, (b, c)) = h
      last.con(n, bs, s, p, e, x, rest, a, b, last(rest, T.Entry.depth(x), bs, s, p, e, c))

# Fewer entries
# -------------

def entries.down(es: List<&2, T.Entry>, +n: Nat, +m: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, l: Gc.Le(n, m), h: T.Entries.fine(es, bs, s, p, m)) -> T.Entries.fine(es, bs, s, p, n):
  match es:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, (b, c)) = h
      (K.le.trans(n, m, Len(T.Entry.under(x)), l, a), (b, c))

def less.if(b: Bool, +e: T.Entry, +rest: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +a: Gc.Le(n, Len(T.Entry.under(e))), f: T.Entry.fine(bs, s, p, e), ih: T.Entries.fine(rest, bs, s, p, T.Entry.depth(e))) ->
  T.Entries.fine(Bool.pick(List<&2, T.Entry>, b, rest, Con{e, rest}), bs, s, p, n):
  match b:
    case True{}:
      entries.down(rest, n, T.Entry.depth(e), bs, s, p, K.le.trans(n, Len(T.Entry.under(e)), T.Entry.depth(e), a, le.pred(Len(T.Entry.under(e)), T.Entry.depth(e), under.depth(e))), ih)
    case False{}:
      (a, (f, ih))

def less.fine(es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +id: Nat, h: T.Entries.fine(es, bs, s, p, n)) -> T.Entries.fine(T.Entries.less(es, id), bs, s, p, n):
  match es:
    case Nil{}:
      Unit{}
    case Con{T.Entry.closed{+f, +fs}, +rest}:
      (a, (b, c)) = h
      (a, (b, less.fine(rest, 1n+Len(fs), bs, s, p, id, c)))
    case Con{T.Entry{+j, +o, +q, +fs}, +rest}:
      (a, (b, c)) = h
      less.if(Nat.is_eq(j, id), T.Entry{j, o, q, fs}, T.Entries.less(rest, id), n, bs, s, p, a, b, less.fine(rest, T.Entry.depth(T.Entry{j, o, q, fs}), bs, s, p, id, c))

# the last one is one of those that go
def less.last(es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +p: T.Phase, +fs: P.Fs()) -> {T.Entries.less(List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}]), id) == T.Entries.less(es, id) : List<&2, T.Entry>}:
  match es:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : {Bool.pick(List<&2, T.Entry>, _, Nil{}, [T.Entry{id, o, p, fs}]) == Nil{} : List<&2, T.Entry>}
      {==}
    case Con{T.Entry.closed{+f, +gs}, +rest}:
      Equal.cong(List<&2, T.Entry>, List<&2, T.Entry>, z => Con{T.Entry.closed{f, gs}, z}, T.Entries.less(List.append(&2, T.Entry, rest, [T.Entry{id, o, p, fs}]), id), T.Entries.less(rest, id), less.last(rest, id, o, p, fs))
    case Con{T.Entry{+j, +o1, +p1, +gs}, +rest}:
      Equal.cong(List<&2, T.Entry>, List<&2, T.Entry>, +z => Bool.pick(List<&2, T.Entry>, Nat.is_eq(j, id), z, Con{T.Entry{j, o1, p1, gs}, z}), T.Entries.less(List.append(&2, T.Entry, rest, [T.Entry{id, o, p, fs}]), id), T.Entries.less(rest, id), less.last(rest, id, o, p, fs))

# The proofs of two statements
# ----------------------------

def fewer() -> S.Less.fine():
  +bs => +s => +p => +n => +es => +id => h => less.fine(es, n, bs, s, p, id, h)

def first.low(+n: Nat, +fs: P.Fs(), +es: List<&2, T.Entry>, h: Below(n, fs, es)) -> S.Entries.low(es, fs):
  (_, l) = h
  l

def first() -> S.Low.first():
  +bs => +s => +n => +x => +f => +fs => +es => +e => h => first.low(n, fs, es, below(es, n, bs, s, T.Point.call{Ss.Give.call(x, Con{f, fs})}, f, fs, e, B.give.frames(x, Con{f, fs}), h))
