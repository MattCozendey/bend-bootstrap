# The call beside of an offer is wrong when it comes to a wrong step above its frames
# ====================================================================================
#
# LEMMA beside: T.Comes.above to wrong gives Fo.Beside.is_wrong, or a value that the frame does not take. LEMMA right: so a program that is right has no such work

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./wrong_near.bend as Wn
import ./lanes_state.bend as T
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_gets.bend as I
import ./lanes_wrong.bend as Wr
import ./lanes_live.bend as V

# the state before the wrong step
# -------------------------------

def Last(+bs: T.Blocks(), +t: Fl.Step, +fs: P.Fs()) -> Data:
  Hp.Ex(Nat, k => Hp.Ex(Fl.State, s => Gc.And({Fl.State.run(k, bs, t) == Fl.Step.next{s} : Fl.Step}, Gc.And({Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step}, Ss.Above(k, bs, t, fs)))))

def last.con(+bs: T.Blocks(), +s: Fl.State, +fs: P.Fs(), +z: Ss.Above(0n, bs, Fl.Step.next{s}, fs), h: Last(bs, Fl.State.step(bs, s), fs)) -> Last(bs, Fl.Step.next{s}, fs):
  match s z h:
    case Fl.State{+c, +e, +gs} z Tuple{+k, Tuple{+u, Tuple{+q, Tuple{+w, +a}}}}:
      (1n+k, (u, (q, (w, (z, a)))))

def last.first(s: Fl.State, +bs: T.Blocks(), +fs: P.Fs(), +z: Ss.Above(0n, bs, Fl.Step.next{s}, fs), e: {Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step}) -> Last(bs, Fl.Step.next{s}, fs):
  match s z e:
    case Fl.State{+c, +v, +gs} z e:
      (0n, (Fl.State{c, v, gs}, ({==}, (e, z))))

def first(+m: Nat, +bs: T.Blocks(), +s: Fl.State, +fs: P.Fs(), a: Ss.Above(m, bs, Fl.Step.next{s}, fs)) -> Ss.Above(0n, bs, Fl.Step.next{s}, fs):
  match m s a:
    case 0n Fl.State{+c, +e, +gs} a:
      a
    case 1n+(+k) Fl.State{+c, +e, +gs} Tuple{z, _}:
      z

def more(m: Nat, +bs: T.Blocks(), +s: Fl.State, +fs: P.Fs(), a: Ss.Above(1n+m, bs, Fl.Step.next{s}, fs)) -> Ss.Above(m, bs, Fl.State.step(bs, s), fs):
  match s a:
    case Fl.State{+c, +e, +gs} Tuple{_, r}:
      r

def Is.wrong(t: Fl.Step) -> Bool:
  match t:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

def No(-G: Type, r: Fl.Step, +w: {Is.wrong(r) == False{} : Bool}, e: {r == Fl.Step.wrong{} : Fl.Step}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Is.wrong(r), False{}, Equal.sym(Bool, Is.wrong(r), True{}, Equal.cong(Fl.Step, Bool, z => Is.wrong(z), r, Fl.Step.wrong{}, e)), w))

def last.at(r: Fl.Step, +k: Nat, +bs: T.Blocks(), +s: Fl.State, +fs: P.Fs(), +e: {Fl.State.step(bs, s) == r : Fl.Step}, +z: Ss.Above(0n, bs, Fl.Step.next{s}, fs), q: {Fl.State.run(1n+k, bs, r) == Fl.Step.wrong{} : Fl.Step}, a: Ss.Above(k, bs, r, fs),
  ih: @+u: Fl.State -> {Fl.State.run(k, bs, Fl.State.step(bs, u)) == Fl.Step.wrong{} : Fl.Step} -> Ss.Above(k, bs, Fl.Step.next{u}, fs) -> Last(bs, Fl.Step.next{u}, fs)) -> Last(bs, Fl.Step.next{s}, fs):
  match r:
    case Fl.Step.next{+u}:
      last.con(bs, s, fs, z, (%Equal.sym(Fl.Step, Fl.State.step(bs, s), Fl.Step.next{u}, e) : Last(bs, _, fs); ih(u)(q)(a)))
    case Fl.Step.wrong{}:
      last.first(s, bs, fs, z, e)
    case Fl.Step.done{+v}:
      No(Last(bs, Fl.Step.next{s}, fs), Fl.Step.done{v}, {==}, q)
    case Fl.Step.stuck{}:
      No(Last(bs, Fl.Step.next{s}, fs), Fl.Step.stuck{}, {==}, q)

def last(m: Nat, +bs: T.Blocks(), +s: Fl.State, +fs: P.Fs(), +q: {Fl.State.run(m, bs, Fl.State.step(bs, s)) == Fl.Step.wrong{} : Fl.Step}, +a: Ss.Above(m, bs, Fl.Step.next{s}, fs)) -> Last(bs, Fl.Step.next{s}, fs):
  match m:
    case 0n:
      last.first(s, bs, fs, a, Equal.trans(Fl.Step, Fl.State.step(bs, s), Fl.State.run(0n, bs, Fl.State.step(bs, s)), Fl.Step.wrong{}, Equal.sym(Fl.Step, Fl.State.run(0n, bs, Fl.State.step(bs, s)), Fl.State.step(bs, s), Wn.run.zero(bs, Fl.State.step(bs, s))), q))
    case 1n+(+k):
      last.at(Fl.State.step(bs, s), k, bs, s, fs, {==}, first(1n+k, bs, s, fs, a), q, more(k, bs, s, fs, a), +u => p => b => last(k, bs, u, fs, p, b))

def last.of(n: Nat, +bs: T.Blocks(), +s: Fl.State, +fs: P.Fs(), q: {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.wrong{} : Fl.Step}, a: Ss.Above(Nat.sub(n, 1n), bs, Fl.Step.next{s}, fs)) -> Last(bs, Fl.Step.next{s}, fs):
  match n:
    case 0n:
      No(Last(bs, Fl.Step.next{s}, fs), Fl.Step.next{s}, {==}, q)
    case 1n+(+m):
      last(m, bs, s, fs, q, (%B.sub.zero(m) : Ss.Above(_, bs, Fl.Step.next{s}, fs); a))

# the call beside
# ---------------

# it gives a value that its frame does not take
def Refused(+bs: T.Blocks(), +b: Nc.Beside, +gs: P.Fs()) -> Data:
  Hp.Ex(Fl.Val, y => Gc.And(E.Up(bs, T.Beside.go(b, gs), Fl.Step.ret(bs, y, Nc.Beside.frames(b, gs)), Nc.Beside.frames(b, gs)), {Fl.Step.ret(bs, y, Nc.Beside.frames(b, gs)) == Fl.Step.wrong{} : Fl.Step}))

def Go(+c: Fl.Code, +e: Fl.Val, +g: Fl.Frame, +js: P.Fs(), +gs: P.Fs()) -> Fl.Step:
  P.At(c, e, Nil{}, Con{g, P.On(js, gs)})

def run.more(+k: Nat, +bs: T.Blocks(), +t: Fl.Step, +s: Fl.State, +r: Fl.Step, +q: {Fl.State.run(k, bs, t) == Fl.Step.next{s} : Fl.Step}, +e: {Fl.State.step(bs, s) == r : Fl.Step}) -> {Fl.State.run(1n+k, bs, t) == r : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(1n+k, bs, t), Fl.State.step(bs, s), r, B.next.run(k, bs, t, s, q), e)

def ends.by(o: Ex.Out, +bs: T.Blocks(), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +ho: Nc.Holes(), +js: P.Fs(), +gs: P.Fs(), +k: Nat, +d: Fl.Code, +u: Fl.Val, +ks: P.Fs(), +q: {Fl.State.run(k, bs, Go(c, e, g, js, gs)) == P.At(d, u, ks, Con{g, P.On(js, gs)}) : Fl.Step},
  +a: Ss.Above(k, bs, Go(c, e, g, js, gs), Con{g, P.On(js, gs)}), +x: {Lp.Does(bs, d, u, ks) == o : Ex.Out}, +t: {Fl.State.step(bs, Fl.State{d, u, P.On(ks, Con{g, P.On(js, gs)})}) == Ex.Out.step(bs, o, g, P.On(js, gs)) : Fl.Step}, +v: {Ex.Out.step(bs, o, g, P.On(js, gs)) == Fl.Step.wrong{} : Fl.Step}) ->
  Either<Fo.Beside.is_wrong(bs, Nc.Beside{c, e, hs, g, ho, js}), Refused(bs, Nc.Beside{c, e, hs, g, ho, js}, gs)>:
  match o:
    case Ex.Out.on{+d2, +u2, +ls}:
      No(Either<Fo.Beside.is_wrong(bs, Nc.Beside{c, e, hs, g, ho, js}), Refused(bs, Nc.Beside{c, e, hs, g, ho, js}, gs)>, Ex.Out.step(bs, Ex.Out.on{d2, u2, ls}, g, P.On(js, gs)), {==}, v)
    case Ex.Out.stuck{}:
      No(Either<Fo.Beside.is_wrong(bs, Nc.Beside{c, e, hs, g, ho, js}), Refused(bs, Nc.Beside{c, e, hs, g, ho, js}, gs)>, Ex.Out.step(bs, Ex.Out.stuck{}, g, P.On(js, gs)), {==}, v)
    case Ex.Out.back{+y}:
      Inr{(y, ((1n+k, (run.more(k, bs, Go(c, e, g, js, gs), Fl.State{d, u, P.On(ks, Con{g, P.On(js, gs)})}, Fl.Step.ret(bs, y, Con{g, P.On(js, gs)}), q, t), (%Equal.sym(Nat, Nat.sub(k, 0n), k, B.sub.zero(k)) : Ss.Above(_, bs, Go(c, e, g, js, gs), Con{g, P.On(js, gs)}); a))), v))}
    case Ex.Out.wrong{}:
      Inl{+f => +fs => (1n+k, run.more(k, bs, Ex.Out.step(bs, Ex.Out.on{c, e, Nil{}}, f, fs), Fl.State{d, u, P.On(ks, Con{f, fs})}, Fl.Step.wrong{}, Lp.all(k, bs, Ex.Out.on{c, e, Nil{}}, d, u, ks, g, P.On(js, gs), a, q, f, fs),
        (%x : {Fl.State.step(bs, Fl.State{d, u, Ex.Below(ks, f, fs)}) == Ex.Out.step(bs, _, f, fs) : Fl.Step}; Lp.does(bs, d, u, ks, f, fs))))}

def ends(o: Ex.Out, +bs: T.Blocks(), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +ho: Nc.Holes(), +js: P.Fs(), +gs: P.Fs(), +k: Nat, +d: Fl.Code, +u: Fl.Val, +ks: P.Fs(), +q: {Fl.State.run(k, bs, Go(c, e, g, js, gs)) == P.At(d, u, ks, Con{g, P.On(js, gs)}) : Fl.Step},
  +a: Ss.Above(k, bs, Go(c, e, g, js, gs), Con{g, P.On(js, gs)}), +w: {Fl.State.step(bs, Fl.State{d, u, P.On(ks, Con{g, P.On(js, gs)})}) == Fl.Step.wrong{} : Fl.Step}, +x: {Lp.Does(bs, d, u, ks) == o : Ex.Out}) -> Either<Fo.Beside.is_wrong(bs, Nc.Beside{c, e, hs, g, ho, js}), Refused(bs, Nc.Beside{c, e, hs, g, ho, js}, gs)>:
  +t = {(%x : {Fl.State.step(bs, Fl.State{d, u, P.On(ks, Con{g, P.On(js, gs)})}) == Ex.Out.step(bs, _, g, P.On(js, gs)) : Fl.Step}; Lp.does(bs, d, u, ks, g, P.On(js, gs))) : {Fl.State.step(bs, Fl.State{d, u, P.On(ks, Con{g, P.On(js, gs)})}) == Ex.Out.step(bs, o, g, P.On(js, gs)) : Fl.Step}}
  +v = {Equal.trans(Fl.Step, Ex.Out.step(bs, o, g, P.On(js, gs)), Fl.State.step(bs, Fl.State{d, u, P.On(ks, Con{g, P.On(js, gs)})}), Fl.Step.wrong{}, Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{d, u, P.On(ks, Con{g, P.On(js, gs)})}), Ex.Out.step(bs, o, g, P.On(js, gs)), t), w) : {Ex.Out.step(bs, o, g, P.On(js, gs)) == Fl.Step.wrong{} : Fl.Step}}
  ends.by(o, bs, c, e, hs, g, ho, js, gs, k, d, u, ks, q, a, x, t, v)

def ends.at(s: Fl.State, +bs: T.Blocks(), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +ho: Nc.Holes(), +js: P.Fs(), +gs: P.Fs(), +k: Nat, +q: {Fl.State.run(k, bs, Go(c, e, g, js, gs)) == Fl.Step.next{s} : Fl.Step}, +w: {Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step}, +a: Ss.Above(k, bs, Go(c, e, g, js, gs), Con{g, P.On(js, gs)}),
  o: P.Over(B.frames.of(s), Con{g, P.On(js, gs)})) -> Either<Fo.Beside.is_wrong(bs, Nc.Beside{c, e, hs, g, ho, js}), Refused(bs, Nc.Beside{c, e, hs, g, ho, js}, gs)>:
  match s o:
    case Fl.State{+d, +u, +ls} Tuple{+ks, +r}:
      ends(Lp.Does(bs, d, u, ks), bs, c, e, hs, g, ho, js, gs, k, d, u, ks, (%r : {Fl.State.run(k, bs, Go(c, e, g, js, gs)) == Fl.Step.next{Fl.State{d, u, _}} : Fl.Step}; q), a, (%r : {Fl.State.step(bs, Fl.State{d, u, _}) == Fl.Step.wrong{} : Fl.Step}; w), {==})

def ends.of(+bs: T.Blocks(), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +ho: Nc.Holes(), +js: P.Fs(), +gs: P.Fs(), h: Last(bs, Go(c, e, g, js, gs), Con{g, P.On(js, gs)})) -> Either<Fo.Beside.is_wrong(bs, Nc.Beside{c, e, hs, g, ho, js}), Refused(bs, Nc.Beside{c, e, hs, g, ho, js}, gs)>:
  (+k, (+s, (+q, (+w, +a)))) = h
  ends.at(s, bs, c, e, hs, g, ho, js, gs, k, q, w, a, G.path.frames(s, k, bs, Go(c, e, g, js, gs), Con{g, P.On(js, gs)}, q, a))

# LEMMA
def beside(b: Nc.Beside, +bs: T.Blocks(), +gs: P.Fs(), h: T.Comes.above(bs, T.Beside.go(b, gs), Fl.Step.wrong{}, Nc.Beside.frames(b, gs))) -> Either<Fo.Beside.is_wrong(bs, b), Refused(bs, b, gs)>:
  match b:
    case Nc.Beside{+c, +e, +hs, +g, +ho, +js}:
      (+n, (+q, +a)) = h
      ends.of(bs, c, e, hs, g, ho, js, gs, last.of(n, bs, Fl.State{c, e, Con{g, P.On(js, gs)}}, Con{g, P.On(js, gs)}, q, a))

def refused(b: Nc.Beside, +bs: T.Blocks(), +gs: P.Fs(), +y: Fl.Val, e: {Fl.Step.ret(bs, y, Nc.Beside.frames(b, gs)) == Fl.Step.wrong{} : Fl.Step}, z: I.Took(bs, y, I.frame(b))) -> I.Lost(bs, y, I.frame(b)):
  match b z:
    case Nc.Beside{_, _, _, +g, _, +js} Inl{l}:
      l
    case Nc.Beside{_, _, _, +g, _, +js} Inr{Tuple{+c, +t}}:
      No(I.Lost(bs, y, g), Fl.Step.next{Fl.State{c, Fl.Val.con{y, I.env(g)}, P.On(js, gs)}}, {==}, (%I.takes.all(bs, y, g, c, P.On(js, gs), t) : {_ == Fl.Step.wrong{} : Fl.Step}; e))

def right.refused(+bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, +gs: P.Fs(), +r: V.Real(bs, s, o), t: @+u: T.Offer -> @+fs: P.Fs() -> @+y: Fl.Val -> V.Real(bs, s, u) -> T.Comes(bs, T.Beside.go(T.Offer.beside(u), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(u), fs))) -> Wr.Takes(bs, u), h: Refused(bs, T.Offer.beside(o), gs)) -> Empty:
  (+y, (+u, +e)) = h
  Wr.lost.not(I.frame(T.Offer.beside(o)), bs, y, Fl.Val.opq{}, refused(T.Offer.beside(o), bs, gs, y, e, I.takes.or(bs, y, I.frame(T.Offer.beside(o)))), t(o)(gs)(y)(r)(G.up.comes(bs, T.Beside.go(T.Offer.beside(o), gs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), gs)), Nc.Beside.frames(T.Offer.beside(o), gs), u)))

def right.or(+bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, +gs: P.Fs(), +r: V.Real(bs, s, o), h: Either<Fo.Beside.is_wrong(bs, T.Offer.beside(o)), Refused(bs, T.Offer.beside(o), gs)>, rt: V.Right(bs, s)) -> Empty:
  match h:
    case Inl{w}:
      (_, (b, _)) = rt
      b(o)(r)(w)
    case Inr{w}:
      (_, (_, (t, _))) = rt
      right.refused(bs, s, o, gs, r, t, w)

# LEMMA: in a program that is right the work for an offer comes to no wrong step
def right(+bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, +gs: P.Fs(), +r: V.Real(bs, s, o), rt: V.Right(bs, s), h: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), gs), Fl.Step.wrong{}, Nc.Beside.frames(T.Offer.beside(o), gs))) -> Empty:
  right.or(bs, s, o, gs, r, beside(T.Offer.beside(o), bs, gs, h), rt)
