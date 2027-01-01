# What a blank offer cannot be
# ============================
#
# S.Offer.fine of ./lanes_state.bend has two cases: the code of the frame comes to a call beside (S.Offer.comes), or the offer is blank (S.Offer.blank). The users of a task, an entry or a value
# take the lemmas of this file, and do not open the text. A blank offer is never both (`never`). The work for it is at the entry of its frame and nowhere else (Bare): no frame of a call
# beside waits there (`short`), it goes over no block (`first.not`), and it does not wait (`waits`). So a task of which one of these is known has an offer with a call beside (`works`).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_quiet_choice.bend as Qc

# the work for a blank offer
def Bare(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point) -> Data:
  Gc.And(T.Offer.blank(bs, o), {p == T.Point.call{T.Offer.enter(o, fs)} : T.Point})

# the work for an offer with a call beside
def Works(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point) -> Type:
  T.Offer.comes(bs, o) & Either<{p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))>

def works(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point, no: Bare(bs, o, fs, p) -> Empty, k: Either<Bare(bs, o, fs, p), Works(bs, o, fs, p)>) -> Works(bs, o, fs, p):
  match k:
    case Inl{+b}:
      Empty.absurd(Works(bs, o, fs, p), no(b))
    case Inr{w}:
      w

def point.call(p: T.Point, +d: Ss.Call) -> Ss.Call:
  match p:
    case T.Point.call{c}:
      c
    case _:
      d

def point.eq(+c: Ss.Call, +d: Ss.Call, +q: {T.Point.call{c} == T.Point.call{d} : T.Point}) -> {c == d : Ss.Call}:
  Equal.cong(T.Point, Ss.Call, z => point.call(z, c), T.Point.call{c}, T.Point.call{d}, q)

# the call beside is not there
# ----------------------------

def never(+bs: P.Bls(), o: T.Offer, h: T.Offer.blank(bs, o), c: T.Offer.comes(bs, o)) -> Empty:
  match o:
    case T.Offer{Fl.Frame{+g, +vs}, +b}:
      (_, (+a, (+e, (_, +n)))) = h
      (+k, +q) = c
      K.none.some(Nc.Beside, Empty, b, Equal.trans(Maybe<&2, Nc.Beside>, None{}, Nc.Frame.beside(k, bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}), Some{b},
        Equal.sym(Maybe<&2, Nc.Beside>, Nc.Frame.beside(k, bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}), None{}, Qc.never(k, bs, g, vs, a, e, n)), q))

def bare.not(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point, +c: T.Offer.comes(bs, o), h: Bare(bs, o, fs, p)) -> Empty:
  (b, _) = h
  never(bs, o, b, c)

# an offer that has a call beside
def comes.of(+bs: P.Bls(), +o: T.Offer, no: T.Offer.blank(bs, o) -> Empty, h: T.Offer.fine(bs, o)) -> T.Offer.comes(bs, o):
  match h:
    case Inl{c}:
      c
    case Inr{b}:
      Empty.absurd(T.Offer.comes(bs, o), no(b))

# the frames that wait
# --------------------

def enter.len(o: T.Offer, +bs: P.Bls(), +fs: P.Fs(), h: T.Offer.blank(bs, o)) -> Gc.Le(1n+E.Len(T.Call.frames(T.Offer.enter(o, fs))), E.Len(Nc.Beside.frames(T.Offer.beside(o), fs))):
  match o:
    case T.Offer{Fl.Frame{+g, +vs}, +b}:
      (+e, _) = h
      %Equal.sym(Nc.Beside, b, T.Offer.none(Fl.Frame{g, vs}), e) : Gc.Le(1n+1n+E.Len(fs), E.Len(Nc.Beside.frames(_, fs)))
      K.le.refl(1n+1n+E.Len(fs))

def short(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point, +l: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(T.Point.stay(p))), h: Bare(bs, o, fs, p)) -> Empty:
  (+b, +q) = h
  E.no.longer(Empty, E.Len(T.Call.frames(T.Offer.enter(o, fs))), K.le.trans(1n+E.Len(T.Call.frames(T.Offer.enter(o, fs))), E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(T.Call.frames(T.Offer.enter(o, fs))), enter.len(o, bs, fs, b),
    (%q : Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(T.Point.stay(_))); l)))

def is_call(p: T.Point) -> Bool:
  match p:
    case T.Point.call{_}:
      True{}
    case T.Point.waits{_, _, _, _}:
      False{}

def waits(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +id: Nat, +u: T.Offer, +r: Nc.Beside, +gs: P.Fs(), h: Bare(bs, o, fs, T.Point.waits{id, u, r, gs})) -> Empty:
  (_, q) = h
  K.ff(Empty, Equal.cong(T.Point, Bool, z => is_call(z), T.Point.waits{id, u, r, gs}, T.Point.call{T.Offer.enter(o, fs)}, q))

# the call at the entry
# ---------------------

def start.few(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: P.Fs()) -> Gc.Le(E.Len(Ss.Step.frames(Fl.Step.start(ok, c, vs, fs))), E.Len(fs)):
  match ok:
    case True{}:
      K.le.refl(E.Len(fs))
    case False{}:
      K.le.of_zero(E.Len(fs))

def enter.few(m: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: P.Fs()) -> Gc.Le(E.Len(Ss.Step.frames(Fl.Step.enter(m, w, vs, fs))), E.Len(fs)):
  match m:
    case Some{Fl.Block{+f, +w2, +n, +c}}:
      start.few(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs)
    case None{}:
      K.le.of_zero(E.Len(fs))

def enter.rest(o: T.Offer, +bs: P.Bls(), +fs: P.Fs()) -> Gc.Le(E.Len(S.Call.rest(bs, T.Offer.enter(o, fs))), E.Len(fs)):
  match o:
    case T.Offer{Fl.Frame{+f, +vs}, _}:
      enter.few(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, fs)

# the frame of the offer has not the frames of the call beside below it
def first.not(+o: T.Offer, -G: Type, +c: Ss.Call, +fs: P.Fs(), +bs: P.Bls(), +l: P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), +e: {c == T.Offer.enter(o, fs) : Ss.Call}) -> G:
  E.no.longer(G, E.Len(fs), K.le.trans(1n+E.Len(fs), E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(fs), E.beside.len(T.Offer.beside(o), fs),
    K.le.trans(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(S.Call.rest(bs, c)), E.Len(fs), E.over.len(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), l),
      (%Equal.sym(Ss.Call, c, T.Offer.enter(o, fs), e) : Gc.Le(E.Len(S.Call.rest(bs, _)), E.Len(fs)); enter.rest(o, bs, fs)))))

def rest.not(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +l: P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), h: Bare(bs, o, fs, T.Point.call{c})) -> Empty:
  (_, +q) = h
  first.not(o, Empty, c, fs, bs, l, point.eq(c, T.Offer.enter(o, fs), q))

# the lane is at the frame f, and the frames of a call beside are all below it
def under.not(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +x: Fl.Val, +f: Fl.Frame, +fs: P.Fs(), +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs)), h: Bare(bs, o, gs, T.Point.call{Ss.Give.call(x, Con{f, fs})})) -> Empty:
  short(bs, o, gs, T.Point.call{Ss.Give.call(x, Con{f, fs})}, (%Equal.sym(P.Fs(), T.Call.frames(Ss.Give.call(x, Con{f, fs})), Con{f, fs}, B.give.frames(x, Con{f, fs})) : Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(_));
    K.le.trans(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs), 1n+E.Len(fs), n, K.le.right(1n, E.Len(fs)))), h)

# the own work gives a value
def gives.len(b: Nc.Beside, +y: Fl.Val, +fs: P.Fs()) -> Gc.Le(E.Len(Nc.Beside.frames(b, fs)), E.Len(T.Call.frames(Ss.Give.call(y, Nc.Beside.frames(b, fs))))):
  match b:
    case Nc.Beside{_, _, _, +g, _, +js}:
      %Equal.sym(P.Fs(), T.Call.frames(Ss.Give.call(y, Con{g, P.On(js, fs)})), Con{g, P.On(js, fs)}, B.give.frames(y, Con{g, P.On(js, fs)})) : Gc.Le(E.Len(Con{g, P.On(js, fs)}), E.Len(_))
      K.le.refl(E.Len(Con{g, P.On(js, fs)}))

def gives.not(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +y: Fl.Val, h: Bare(bs, o, fs, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))})) -> Empty:
  short(bs, o, fs, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, gives.len(T.Offer.beside(o), y, fs), h)

# a task that has the frames of its own work
# -------------------------------------------

# the offer that the task works for has a call beside
def Sure(own: Maybe<&2, T.Own>, +bs: P.Bls()) -> Data:
  match own:
    case None{}:
      Unit
    case Some{T.Own{_, +o, _}}:
      T.Offer.comes(bs, o)

def sure.of(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point, k: Works(bs, o, fs, p)) -> Either<Bare(bs, o, fs, p), Works(bs, o, fs, p)> & T.Offer.comes(bs, o):
  (+f, e) = k
  (Inr{(f, e)}, f)

def sure(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +n: Gc.Le(T.Own.depth(own), E.Len(T.Point.stay(p))), k: T.Task.comes(bs, s, own, p)) -> T.Task.comes(bs, s, own, p) & Sure(own, bs):
  match own:
    case None{}:
      (k, Unit{})
    case Some{T.Own{_, +o, +fs}}:
      sure.of(bs, o, fs, p, works(bs, o, fs, p, +q => short(bs, o, fs, p, n, q), k))

# an entry that waits above the own work
def deep(+p: T.Point, +f: Fl.Frame, +fs: P.Fs(), +n: Nat, +m: Gc.Le(n, E.Len(fs)), +v: P.Over(T.Point.stay(p), Con{f, fs})) -> Gc.Le(n, E.Len(T.Point.stay(p))):
  K.le.trans(n, E.Len(fs), E.Len(T.Point.stay(p)), m, K.le.trans(E.Len(fs), 1n+E.Len(fs), E.Len(T.Point.stay(p)), K.le.right(1n, E.Len(fs)), E.over.len(T.Point.stay(p), Con{f, fs}, v)))
