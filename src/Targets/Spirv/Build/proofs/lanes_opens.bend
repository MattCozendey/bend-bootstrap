# The offers of a fine task are as Went asks
# ==========================================
#
# For the owners of Lane.law: W.Task.new of lanes_went.bend asks of a task that did a step where its open offers wait. FACT new: S.Task.fine says so already. What is left to show is that the task has begun (S.Call.is_own is false), and
# that it has at most 8 offers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/left.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_went.bend as W
import ./lanes_costs.bend as C

def Fs() -> Data:
  L.Fs()

def Ends(+fs: Fs(), +gs: Fs()) -> Data:
  Hp.Ex(Fs(), us => {fs == L.On(us, gs) : Fs()})

def tail(fs: Fs()) -> Fs():
  match fs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

# two ends of the same frames
def ends(js: Fs(), vs: Fs(), +f: Fl.Frame, +fs: Fs(), +gs: Fs(), +l: L.Le(L.Len(gs), L.Len(fs)), +e: {L.On(js, Con{f, fs}) == L.On(vs, gs) : Fs()}) -> Ends(fs, gs):
  match js vs:
    case Nil{} Con{+v, +r}:
      (r, Equal.cong(Fs(), Fs(), z => tail(z), Con{f, fs}, Con{v, L.On(r, gs)}, e))
    case Con{+j, +q} Con{+v, +r}:
      ends(q, r, f, fs, gs, l, Equal.cong(Fs(), Fs(), z => tail(z), Con{j, L.On(q, Con{f, fs})}, Con{v, L.On(r, gs)}, e))
    case +js0 Nil{}:
      L.less.no(Ends(fs, gs), L.Len(fs), K.le.trans(1n+L.Len(fs), L.Len(gs), L.Len(fs), (%e : L.Le(1n+L.Len(fs), L.Len(_)); %Equal.sym(Nat, L.Len(L.On(js0, Con{f, fs})), Nat.add(L.Len(js0), 1n+L.Len(fs)), L.len.on(js0, Con{f, fs})) : L.Le(1n+L.Len(fs), _); L.le.right(L.Len(js0), 1n+L.Len(fs))), l))

# One entry
# ---------

def Open(+bl: S.Blocks(), +f: Fl.Frame, +b: Nc.Beside, +p: S.Point, +fs: Fs(), +gs: Fs()) -> Data:
  Gc.And(S.Offer.fine(bl, S.Offer{f, b}), Gc.And(Hp.Ex(Fs(), us => {S.Point.stay(p) == L.On(us, Con{f, fs}) : Fs()}), Ends(fs, gs)))

def open.at(+bl: S.Blocks(), +f: Fl.Frame, +b: Nc.Beside, +p: S.Point, +fs: Fs(), +gs: Fs(), l: L.Le(L.Len(gs), L.Len(fs)), o: S.Offer.fine(bl, S.Offer{f, b}), st: S.On(S.Point.stay(p), Con{f, fs}), g: Ends(S.Point.stay(p), gs)) -> Open(bl, f, b, p, fs, gs):
  (+js, +e) = st
  (+vs, +d) = g
  (o, ((js, e), ends(js, vs, f, fs, gs, l, Equal.trans(Fs(), L.On(js, Con{f, fs}), S.Point.stay(p), L.On(vs, gs), Equal.sym(Fs(), S.Point.stay(p), L.On(js, Con{f, fs}), e), d))))

def deep.self(r: Nc.Beside, +fs: Fs()) -> L.Le(L.Len(fs), L.Len(Nc.Beside.frames(r, fs))):
  match r:
    case Nc.Beside{_, _, _, +g, _, +js}:
      %Equal.sym(Nat, L.Len(L.On(js, fs)), Nat.add(L.Len(js), L.Len(fs)), L.len.on(js, fs)) : L.Le(L.Len(fs), 1n+_)
      L.le.right(1n+L.Len(js), L.Len(fs))

def up(+n: Nat, h: L.Le(0n, n)) -> L.Le(n, 1n+n):
  K.le.succ(n, n, K.le.refl(n))

def opens(es: List<&2, S.Entry>, +bl: S.Blocks(), +s: Fl.Step, +p: S.Point, +n: Nat, +gs: Fs(), +l: L.Le(L.Len(gs), n), +g: Ends(S.Point.stay(p), gs), h: S.Entries.fine(es, bl, s, p, n)) -> W.Entries.open(es, bl, p, gs):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry{+id, S.Offer{+f, +b}, S.Phase.open{}, +fs}, +rest}:
      (+a, ((o, st), r)) = h
      +m = {K.le.trans(L.Len(gs), n, L.Len(fs), l, a) : L.Le(L.Len(gs), L.Len(fs))}
      (open.at(bl, f, b, p, fs, gs, m, o, st, g), opens(rest, bl, s, p, 1n+L.Len(fs), gs, K.le.trans(L.Len(gs), L.Len(fs), 1n+L.Len(fs), m, up(L.Len(fs), K.le.of_zero(L.Len(fs)))), g, r))
    case Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      (+a, (_, r)) = h
      opens(rest, bl, s, p, 1n+L.Len(fs), gs, K.le.trans(L.Len(gs), n, 1n+L.Len(fs), l, K.le.trans(n, L.Len(fs), 1n+L.Len(fs), a, up(L.Len(fs), K.le.of_zero(L.Len(fs))))), g, r)
    case Con{S.Entry{+id, +o, S.Phase.self{+q}, +fs}, +rest}:
      (+a, (_, r)) = h
      opens(rest, bl, s, p, L.Len(Nc.Beside.frames(q, fs)), gs, K.le.trans(L.Len(gs), n, L.Len(Nc.Beside.frames(q, fs)), l, K.le.trans(n, L.Len(fs), L.Len(Nc.Beside.frames(q, fs)), a, deep.self(q, fs))), g, r)
    case Con{S.Entry.closed{+f, +fs}, +rest}:
      (+a, (_, r)) = h
      opens(rest, bl, s, p, 1n+L.Len(fs), gs, K.le.trans(L.Len(gs), n, 1n+L.Len(fs), l, K.le.trans(n, L.Len(fs), 1n+L.Len(fs), a, up(L.Len(fs), K.le.of_zero(L.Len(fs))))), g, r)

# The task
# --------

def nil.on(fs: Fs()) -> {fs == L.On(fs, Nil{}) : Fs()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(Fs(), Fs(), l => Con{x, l}, r, L.On(r, Nil{}), nil.on(r))

def Some.above(+bl: S.Blocks(), +o: S.Offer, +fs: Fs(), +p: S.Point) -> Type:
  S.Comes.above(bl, S.Beside.go(S.Offer.beside(o), fs), S.Point.step(bl, p), Nc.Beside.frames(S.Offer.beside(o), fs)) & S.On(S.Point.stay(p), Nc.Beside.frames(S.Offer.beside(o), fs))

def begun.above(+bl: S.Blocks(), +id: Nat, +o: S.Offer, +fs: Fs(), +p: S.Point, b: W.Point.begun(Some{S.Own{id, o, fs}}, p), h: Either<{p == S.Point.call{S.Offer.enter(o, fs)} : S.Point}, Some.above(bl, o, fs, p)>) -> Ends(S.Point.stay(p), Nc.Beside.frames(S.Offer.beside(o), fs)):
  match h:
    case Inl{e}:
      C.new.begun(o, Ends(S.Point.stay(p), Nc.Beside.frames(S.Offer.beside(o), fs)), id, fs, p, b, e)
    case Inr{x}:
      (_, y) = x
      (+us, e) = y
      (us, e)

def begun.own(+bl: S.Blocks(), +id: Nat, +o: S.Offer, +fs: Fs(), +p: S.Point, b: W.Point.begun(Some{S.Own{id, o, fs}}, p), h: Either<Gc.And(S.Offer.blank(bl, o), {p == S.Point.call{S.Offer.enter(o, fs)} : S.Point}), S.Offer.comes(bl, o) & Either<{p == S.Point.call{S.Offer.enter(o, fs)} : S.Point}, Some.above(bl, o, fs, p)>>) ->
  Ends(S.Point.stay(p), Nc.Beside.frames(S.Offer.beside(o), fs)):
  match h:
    case Inl{Tuple{_, e}}:
      C.new.begun(o, Ends(S.Point.stay(p), Nc.Beside.frames(S.Offer.beside(o), fs)), id, fs, p, b, e)
    case Inr{Tuple{_, x}}:
      begun.above(bl, id, o, fs, p, b, x)

def own.above(own: Maybe<&2, S.Own>, +bl: S.Blocks(), +s: Fl.Step, +p: S.Point, b: W.Point.begun(own, p), h: S.Task.comes(bl, s, own, p)) -> Ends(S.Point.stay(p), W.Own.frames(own)):
  match own:
    case None{}:
      (S.Point.stay(p), nil.on(S.Point.stay(p)))
    case Some{S.Own{+id, +o, +fs}}:
      begun.own(bl, id, o, fs, p, b, h)

def own.deep(own: Maybe<&2, S.Own>) -> L.Le(L.Len(W.Own.frames(own)), S.Own.depth(own)):
  match own:
    case None{}:
      {==}
    case Some{S.Own{_, +o, +fs}}:
      K.le.refl(L.Len(Nc.Beside.frames(S.Offer.beside(o), fs)))

# FACT
def new(+bl: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, f: S.Task.fine(bl, s, S.Task{own, h, p, es}), +b: W.Point.begun(own, p), l: Gc.Le(List.length(&2, S.Entry, es), 8n)) -> W.Task.new(bl, S.Task{own, h, p, es}):
  (c, (_, x)) = f
  (b, (l, opens(es, bl, S.Task.start(bl, s, own), p, S.Own.depth(own), W.Own.frames(own), own.deep(own), own.above(own, bl, s, p, b, c), x)))
