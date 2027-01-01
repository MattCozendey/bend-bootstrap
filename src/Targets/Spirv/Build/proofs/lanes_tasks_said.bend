# What a task of the lanes does: the value of its own work
# ========================================================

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
import ./lanes_tasks_gets.bend as I

# The last step of a call that gives its value
# --------------------------------------------

def first(e: Fl.Val) -> Fl.Val:
  match e:
    case Fl.Val.con{x, _}:
      x
    case _:
      Fl.Val.nil{}

def same.if(+bs: P.Bls(), +x: Fl.Val, +y: Fl.Val, +g: Fl.Frame, +fs: P.Fs(), +d: Fl.Code, +t: I.Takes(bs, y, g, d), +h: {Fl.Step.ret(bs, x, Con{g, fs}) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}, z: I.Took(bs, x, g)) -> {x == y : Fl.Val}:
  match z:
    case Inl{+l}:
      K.ft({x == y : Fl.Val}, Equal.sym(Bool, False{}, True{}, Equal.cong(Fl.Step, Bool, a => Rf.is_next(a), Fl.Step.wrong{}, P.At(d, Fl.Val.con{y, I.env(g)}, Nil{}, fs),
        Equal.trans(Fl.Step, Fl.Step.wrong{}, Fl.Step.ret(bs, x, Con{g, fs}), P.At(d, Fl.Val.con{y, I.env(g)}, Nil{}, fs), Equal.sym(Fl.Step, Fl.Step.ret(bs, x, Con{g, fs}), Fl.Step.wrong{}, I.lost.all(bs, x, g, fs, l)),
          Equal.trans(Fl.Step, Fl.Step.ret(bs, x, Con{g, fs}), Fl.Step.ret(bs, y, Con{g, fs}), P.At(d, Fl.Val.con{y, I.env(g)}, Nil{}, fs), h, I.takes.all(bs, y, g, d, fs, t))))))
    case Inr{Tuple{+c, +u}}:
      Equal.cong(Fl.Step, Fl.Val, a => first(Lp.Step.env(a)), P.At(c, Fl.Val.con{x, I.env(g)}, Nil{}, fs), P.At(d, Fl.Val.con{y, I.env(g)}, Nil{}, fs),
        Equal.trans(Fl.Step, P.At(c, Fl.Val.con{x, I.env(g)}, Nil{}, fs), Fl.Step.ret(bs, x, Con{g, fs}), P.At(d, Fl.Val.con{y, I.env(g)}, Nil{}, fs), Equal.sym(Fl.Step, Fl.Step.ret(bs, x, Con{g, fs}), P.At(c, Fl.Val.con{x, I.env(g)}, Nil{}, fs), I.takes.all(bs, x, g, c, fs, u)),
          Equal.trans(Fl.Step, Fl.Step.ret(bs, x, Con{g, fs}), Fl.Step.ret(bs, y, Con{g, fs}), P.At(d, Fl.Val.con{y, I.env(g)}, Nil{}, fs), h, I.takes.all(bs, y, g, d, fs, t))))

def ends(-X: Type, +bs: P.Bls(), +s: Fl.Step, +y: Fl.Val, +g: Fl.Frame, +fs: P.Fs(), +d: Fl.Code, +t: I.Takes(bs, y, g, d), n: {Rf.is_next(s) == False{} : Bool}, h: {s == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}) -> X:
  Rf.no.next(X, s, Fl.State{d, Fl.Val.con{y, I.env(g)}, fs}, n, Equal.trans(Fl.Step, s, Fl.Step.ret(bs, y, Con{g, fs}), Fl.Step.next{Fl.State{d, Fl.Val.con{y, I.env(g)}, fs}}, h, I.takes.all(bs, y, g, d, fs, t)))

# a step that gives y to the frame g gives it to each frame
def last(o: Ex.Out, +bs: P.Bls(), +y: Fl.Val, +g: Fl.Frame, +fs: P.Fs(), +d: Fl.Code, +t: I.Takes(bs, y, g, d), +h: {Ex.Out.step(bs, o, g, fs) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}, +f: Fl.Frame, +gs: P.Fs()) -> {Ex.Out.step(bs, o, f, gs) == Fl.Step.ret(bs, y, Con{f, gs}) : Fl.Step}:
  match o:
    case Ex.Out.on{+c, +e, +js}:
      Cc.more.not({Ex.Out.step(bs, Ex.Out.on{c, e, js}, f, gs) == Fl.Step.ret(bs, y, Con{f, gs}) : Fl.Step}, bs, P.At(c, e, js, Con{g, fs}), y, g, fs, (c, (e, (js, {==}))), h)
    case Ex.Out.back{+x}:
      Equal.cong(Fl.Val, Fl.Step, z => Fl.Step.ret(bs, z, Con{f, gs}), x, y, same.if(bs, x, y, g, fs, d, t, h, I.takes.or(bs, x, g)))
    case Ex.Out.stuck{}:
      ends({Fl.Step.stuck{} == Fl.Step.ret(bs, y, Con{f, gs}) : Fl.Step}, bs, Fl.Step.stuck{}, y, g, fs, d, t, {==}, h)
    case Ex.Out.wrong{}:
      ends({Fl.Step.wrong{} == Fl.Step.ret(bs, y, Con{f, gs}) : Fl.Step}, bs, Fl.Step.wrong{}, y, g, fs, d, t, {==}, h)

# where a run above some frames is
def run.over(n: Nat, +bs: P.Bls(), s: Fl.Step, +fs: P.Fs(), a: Ss.Above(n, bs, s, fs)) -> P.More(bs, Fl.State.run(n, bs, s), fs):
  match n s:
    case 0n Fl.Step.next{+t}:
      Lp.above.first(0n, bs, Fl.Step.next{t}, fs, a)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (_, r) = a
      run.over(m, bs, Fl.State.step(bs, Fl.State{c, e, gs}), fs, r)
    case 0n Fl.Step.done{+v}:
      Empty.absurd(P.More(bs, Fl.Step.done{v}, fs), a)
    case 0n Fl.Step.stuck{}:
      Empty.absurd(P.More(bs, Fl.Step.stuck{}, fs), a)
    case 0n Fl.Step.wrong{}:
      Empty.absurd(P.More(bs, Fl.Step.wrong{}, fs), a)
    case 1n+(+m) Fl.Step.done{+v}:
      Empty.absurd(P.More(bs, Fl.Step.done{v}, fs), a)
    case 1n+(+m) Fl.Step.stuck{}:
      Empty.absurd(P.More(bs, Fl.Step.stuck{}, fs), a)
    case 1n+(+m) Fl.Step.wrong{}:
      Empty.absurd(P.More(bs, Fl.Step.wrong{}, fs), a)

# The value of a call beside
# --------------------------

def gives.at(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +y: Fl.Val, +g: Fl.Frame, +fs: P.Fs(), +d: Fl.Code, +t: I.Takes(bs, y, g, d), +a: Ss.Above(m, bs, P.At(c, e, Nil{}, Con{g, fs}), Con{g, fs}),
  +q: {Fl.State.run(1n+m, bs, P.At(c, e, Nil{}, Con{g, fs})) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}, +f: Fl.Frame, +gs: P.Fs(), w: P.More(bs, Fl.State.run(m, bs, P.At(c, e, Nil{}, Con{g, fs})), Con{g, fs})) -> C.Reaches(bs, P.At(c, e, Nil{}, Con{f, gs}), Fl.Step.ret(bs, y, Con{f, gs})):
  (+k, (+u, (+ks, +z))) = w
  +r = {Lp.all(m, bs, Ex.Out.on{c, e, Nil{}}, k, u, ks, g, fs, a, z, f, gs) : {Fl.State.run(m, bs, P.At(c, e, Nil{}, Con{f, gs})) == P.At(k, u, ks, Con{f, gs}) : Fl.Step}}
  +v = {Equal.trans(Fl.Step, Ex.Out.step(bs, Lp.Does(bs, k, u, ks), g, fs), Fl.State.step(bs, Fl.State{k, u, Ex.Below(ks, g, fs)}), Fl.Step.ret(bs, y, Con{g, fs}), Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{k, u, Ex.Below(ks, g, fs)}), Ex.Out.step(bs, Lp.Does(bs, k, u, ks), g, fs), Lp.does(bs, k, u, ks, g, fs)),
    Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{k, u, Ex.Below(ks, g, fs)}), Fl.State.run(1n+m, bs, P.At(c, e, Nil{}, Con{g, fs})), Fl.Step.ret(bs, y, Con{g, fs}), Equal.sym(Fl.Step, Fl.State.run(1n+m, bs, P.At(c, e, Nil{}, Con{g, fs})), Fl.State.step(bs, Fl.State{k, u, Ex.Below(ks, g, fs)}), P.next.run(m, bs, P.At(c, e, Nil{}, Con{g, fs}), k, u, Ex.Below(ks, g, fs), z)), q)) :
    {Ex.Out.step(bs, Lp.Does(bs, k, u, ks), g, fs) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}}
  (1n+m, Equal.trans(Fl.Step, Fl.State.run(1n+m, bs, P.At(c, e, Nil{}, Con{f, gs})), Fl.State.step(bs, Fl.State{k, u, Ex.Below(ks, f, gs)}), Fl.Step.ret(bs, y, Con{f, gs}), P.next.run(m, bs, P.At(c, e, Nil{}, Con{f, gs}), k, u, Ex.Below(ks, f, gs), r),
    Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{k, u, Ex.Below(ks, f, gs)}), Ex.Out.step(bs, Lp.Does(bs, k, u, ks), f, gs), Fl.Step.ret(bs, y, Con{f, gs}), Lp.does(bs, k, u, ks, f, gs), last(Lp.Does(bs, k, u, ks), bs, y, g, fs, d, t, v, f, gs))))

def gives.run(n: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +y: Fl.Val, +g: Fl.Frame, +fs: P.Fs(), +d: Fl.Code, +t: I.Takes(bs, y, g, d), +a: Ss.Above(Nat.sub(n, 1n), bs, P.At(c, e, Nil{}, Con{g, fs}), Con{g, fs}),
  +q: {Fl.State.run(n, bs, P.At(c, e, Nil{}, Con{g, fs})) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}, +f: Fl.Frame, +gs: P.Fs()) -> C.Reaches(bs, P.At(c, e, Nil{}, Con{f, gs}), Fl.Step.ret(bs, y, Con{f, gs})):
  match n:
    case 0n:
      Cc.more.not(C.Reaches(bs, P.At(c, e, Nil{}, Con{f, gs}), Fl.Step.ret(bs, y, Con{f, gs})), bs, P.At(c, e, Nil{}, Con{g, fs}), y, g, fs, (c, (e, (Nil{}, {==}))), q)
    case 1n+(+m):
      +b = {(%B.sub.zero(m) : Ss.Above(_, bs, P.At(c, e, Nil{}, Con{g, fs}), Con{g, fs}); a) : Ss.Above(m, bs, P.At(c, e, Nil{}, Con{g, fs}), Con{g, fs})}
      gives.at(m, bs, c, e, y, g, fs, d, t, b, q, f, gs, run.over(m, bs, P.At(c, e, Nil{}, Con{g, fs}), Con{g, fs}, b))

def gives(b: Nc.Beside, +bs: P.Bls(), +y: Fl.Val, +fs: P.Fs(), +d: Fl.Code, +t: I.Takes(bs, y, I.frame(b), d), u: E.Up(bs, T.Beside.go(b, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(b, fs)), Nc.Beside.frames(b, fs))) -> Nc.Beside.gives(bs, b, y):
  match b:
    case Nc.Beside{+c, +e, +hs, +g, +ks, +js}:
      (+n, (+q, +a)) = u
      +f => +gs => gives.run(n, bs, c, e, y, g, P.On(js, fs), d, t, a, q, f, gs)

# the state says this of one place of frames
def gives.of(+b: Nc.Beside, +bs: P.Bls(), +y: Fl.Val, h: T.Said.gives(bs, b, y)) -> Nc.Beside.gives(bs, b, y):
  (+fs, (+d, (+t, u))) = h
  gives(b, bs, y, fs, d, t, u)

def all.of(+bs: P.Bls(), +o: T.Offer, +y: Fl.Val, v: T.Said.one(bs, o, y)) -> I.On.all(bs, o, y):
  (f, (w, a)) = v
  (f, (gives.of(T.Offer.beside(o), bs, y, w), a))

def gets() -> S.Gets.fine():
  +bs => +s => +own => +h => +id => +o => +r => +fs => +es => +l => +y => k => v => I.gets.whole(bs, s, own, h, id, o, r, fs, es, l, y, k, all.of(bs, o, y, v))

# THE VALUE OF THE OWN WORK
# -------------------------

def lost.wrong(+b: Nc.Beside, +bs: P.Bls(), +y: Fl.Val, +fs: P.Fs(), +h: I.Lost(bs, y, I.frame(b)), u: E.Up(bs, T.Beside.go(b, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(b, fs)), Nc.Beside.frames(b, fs))) -> T.Comes(bs, T.Beside.go(b, fs), Fl.Step.wrong{}):
  I.lost.comes(b, bs, y, fs, h, G.up.comes(bs, T.Beside.go(b, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(b, fs)), Nc.Beside.frames(b, fs), u))

def said.or(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +y: Fl.Val, f: T.Offer.comes(bs, o), +a: {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}, u: E.Up(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)), Nc.Beside.frames(T.Offer.beside(o), fs)),
  z: I.Took(bs, y, I.frame(T.Offer.beside(o)))) -> Either<T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.wrong{}), T.Said.one(bs, o, y)>:
  match z:
    case Inl{+h}:
      Inl{lost.wrong(T.Offer.beside(o), bs, y, fs, h, u)}
    case Inr{Tuple{+d, +t}}:
      Inr{(f, ((fs, (d, (t, u))), a))}

def value.good(b: Nc.Beside, +y: Fl.Val, +fs: P.Fs(), h: {Ss.Call.is_good(Ss.Give.call(y, Nc.Beside.frames(b, fs))) == True{} : Bool}) -> {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}:
  match b:
    case Nc.Beside{_, _, _, Fl.Frame{+g, +vs}, _, +js}:
      K.and.l(Re.Val.is_good(y, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Re.Val.is_good(y, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(P.On(js, fs)), h))

def said.parts(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +y: Fl.Val, w: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs)),
  +g: T.Call.suits(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), k: Bl.Works(bs, o, fs, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))})) -> Either<T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.wrong{}), T.Said.one(bs, o, y)>:
  (f, _) = k
  said.or(bs, o, fs, y, f, value.good(T.Offer.beside(o), y, fs, K.p2.fst({Ss.Call.is_good(Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))) == True{} : Bool}, T.There(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), g)), E.up.of(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)), Nc.Beside.frames(T.Offer.beside(o), fs),
    (%C.give.step(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)) : T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), _, Nc.Beside.frames(T.Offer.beside(o), fs)); w)), I.takes.or(bs, y, I.frame(T.Offer.beside(o))))

def said.whole(+bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: P.Fs(), +l: Nat, +y: Fl.Val, +es: List<&2, T.Entry>, w: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs)),
  k: T.Task.fine(bs, s, T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, es})) -> Either<T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.wrong{}), T.Said.one(bs, o, y)>:
  (a, (g, _)) = k
  said.parts(bs, o, fs, y, w, g, Bl.works(bs, o, fs, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, +q => Bl.gives.not(bs, o, fs, y, q), a))

def said() -> S.Said.fine():
  +bs => +s => +id => +o => +fs => +l => +y => +es => w => k => said.whole(bs, s, id, o, fs, l, y, es, w, k)
