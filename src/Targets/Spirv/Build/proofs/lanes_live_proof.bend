# Live gives Right: the proof
# ===========================
#
# The frame of an offer waits where a block ends, so with some value y it goes on right. Then Flow comes to the call beside, r, with real values, or it would be wrong. The call b of the
# offer is r with other values in the holes: the two go side by side (Select/proofs/lanes_pair.bend). So b is not wrong on these frames, and it goes on right as r does. An offer inside b
# waits there too, and the same again.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/one.bend as On
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_pair.bend as Pr
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./lanes_state.bend as T
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_gets.bend as I
import ./lanes_wrong.bend as Wr
import ./lanes_live.bend as V

def MC() -> Data:
  Maybe<&2, Ss.Call>

# Steps and holes
# ---------------

def Ev(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step) -> Data:
  Hp.Ex(Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step})

def ev.of(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, h: T.Comes(bs, s, t)) -> Ev(bs, s, t):
  (+n, +e) = h
  (n, e)

def next.not(-X: Type, +s: Fl.State, +t: Fl.Step, +n: {Rf.is_next(t) == False{} : Bool}, h: {Fl.Step.next{s} == t : Fl.Step}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, Rf.is_next(t), False{}, Equal.cong(Fl.Step, Bool, z => Rf.is_next(z), Fl.Step.next{s}, t, h), n))

def Next(+bs: P.Bls(), +g: Fl.Frame) -> Data:
  {Rf.is_next(Fl.Step.ret(bs, Fl.Val.opq{}, [g])) == True{} : Bool}

def hole.at(i: Nat, +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, h: {Nc.Holes.has([0n], i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{x, vs}, i) == Fl.Val.at(Fl.Val.con{y, vs}, i) : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Some{x} == Some{y} : Maybe<&2, Fl.Val>}, h)
    case 1n+(+p):
      {==}

def got.ends(-I: Type, +k: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, w: I & (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike([0n], Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}) -> Cc.Ends(k, bs, [0n], b, f, ws, x))) -> Cc.Ends(k, bs, [0n], b, f, vs, x):
  (_, g) = w
  g(vs, x, ({==}, +i => h => hole.at(i, Fl.Val.opq{}, x, vs, h)))

# A run that goes on right goes on right from each of its steps
# -------------------------------------------------------------

def never(k: Nat, -bs: P.Bls(), -t: Fl.Step, l: V.Live(k, bs, t)) -> V.Never(bs, t):
  match k:
    case 0n:
      l
    case 1n+_:
      +n => l(V.Ask.wrong{n})

# the run from t, which comes to u after a steps
def run.on(+a: Nat, +n: Nat, +bs: P.Bls(), +t: Fl.Step, +u: Fl.Step, +z: Fl.Step, +q: {Fl.State.run(a, bs, t) == u : Fl.Step}, +e: {Fl.State.run(n, bs, u) == z : Fl.Step}) -> {Fl.State.run(Nat.add(a, n), bs, t) == z : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(a, n), bs, t), Fl.State.run(n, bs, Fl.State.run(a, bs, t)), z, Rf.run.add(a, n, bs, t), (%Equal.sym(Fl.Step, Fl.State.run(a, bs, t), u, q) : {Fl.State.run(n, bs, _) == z : Fl.Step}; e))

def never.to(+a: Nat, +bs: P.Bls(), +t: Fl.Step, +u: Fl.Step, +q: {Fl.State.run(a, bs, t) == u : Fl.Step}, n: V.Never(bs, t)) -> V.Never(bs, u):
  +i => +e => n(Nat.add(a, i))(run.on(a, i, bs, t, u, Fl.Step.wrong{}, q, e))

def stops.to(+a: Nat, +bs: P.Bls(), +t: Fl.Step, +u: Fl.Step, +q: {Fl.State.run(a, bs, t) == u : Fl.Step}, +n: Nat, +v: Fl.State, +d: Ss.Call, +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), s: V.Stops(bs, u, n, v, d, js, f, gs)) -> V.Stops(bs, t, Nat.add(a, n), v, d, js, f, gs):
  (+e, r) = s
  (run.on(a, n, bs, t, u, Fl.Step.next{v}, q, e), r)

def Goes(+m: Nat, +bs: P.Bls(), +f: Fl.Frame, +gs: P.Fs()) -> Type:
  Sigma<Fl.Val, y => V.Live(m, bs, Fl.Step.ret(bs, y, Con{f, gs}))>

def to.tells(a: V.Ask, +m: Nat, +b: Nat, +bs: P.Bls(), +t: Fl.Step, +u: Fl.Step, +q: {Fl.State.run(b, bs, t) == u : Fl.Step}, l: V.Live(1n+m, bs, t)) -> V.Tells(bs, u, a, +f => +gs => Goes(m, bs, f, gs)):
  match a:
    case V.Ask.wrong{+n}:
      +e => l(V.Ask.wrong{Nat.add(b, n)})(run.on(b, n, bs, t, u, Fl.Step.wrong{}, q, e))
    case V.Ask.waits{+n, +v, +d, +js, +f, +gs}:
      s => l(V.Ask.waits{Nat.add(b, n), v, d, js, f, gs})(stops.to(b, bs, t, u, q, n, v, d, js, f, gs, s))

def live.to(k: Nat, +bs: P.Bls(), +t: Fl.Step, +u: Fl.Step, +h: Ev(bs, t, u), l: V.Live(k, bs, t)) -> V.Live(k, bs, u):
  match k:
    case 0n:
      (+b, +q) = h
      never.to(b, bs, t, u, q, l)
    case 1n+(+m):
      (+b, +q) = h
      +a => to.tells(a, m, b, bs, t, u, q, l)

# Other values in the holes
# -------------------------

def state(t: Fl.Step, d: Fl.State) -> Fl.State:
  match t:
    case Fl.Step.next{s}:
      s
    case _:
      d

def like.never(+n: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, r: Pr.Par(Fl.State.run(n, bs, s), Fl.State.run(n, bs, t)), +e: {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}, l: V.Never(bs, t)) -> Empty:
  match r:
    case Inl{+h}:
      l(n)(Equal.trans(Fl.Step, Fl.State.run(n, bs, t), Fl.State.run(n, bs, s), Fl.Step.wrong{}, Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(n, bs, t), h), e))
    case Inr{Tuple{+c, Tuple{+x, Tuple{+y, Tuple{+fs, Tuple{+p, _}}}}}}:
      next.not(Empty, Fl.State{c, x, fs}, Fl.Step.wrong{}, {==}, Equal.trans(Fl.Step, Fl.Step.next{Fl.State{c, x, fs}}, Fl.State.run(n, bs, s), Fl.Step.wrong{}, Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.Step.next{Fl.State{c, x, fs}}, p), e))

def like.ask(+m: Nat, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, r: Pr.Par(Fl.State.run(n, bs, s), Fl.State.run(n, bs, t)), +u: Fl.State, +d: Ss.Call, +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), +w: V.Stops(bs, s, n, u, d, js, f, gs), l: V.Live(1n+m, bs, t)) ->
  Sigma<Fl.Val, y => V.Live(m, bs, Fl.Step.ret(bs, y, Con{f, gs}))>:
  match r:
    case Inl{+h}:
      (+e, (+c, +j)) = w
      l(V.Ask.waits{n, u, d, js, f, gs})((Equal.trans(Fl.Step, Fl.State.run(n, bs, t), Fl.State.run(n, bs, s), Fl.Step.next{u}, Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(n, bs, t), h), e), (c, j)))
    case Inr{Tuple{+k, Tuple{+x, Tuple{+y, Tuple{+fs, Tuple{+p, Tuple{+q, +z}}}}}}}:
      (+e, (+c, +j)) = w
      +a = {Fl.State{k, x, fs} : Fl.State}
      +i = {Equal.cong(Fl.Step, Fl.State, v => state(v, a), Fl.Step.next{u}, Fl.Step.next{a}, Equal.trans(Fl.Step, Fl.Step.next{u}, Fl.State.run(n, bs, s), Fl.Step.next{a}, Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.Step.next{u}, e), p)) : {u == a : Fl.State}}
      l(V.Ask.waits{n, Fl.State{k, y, fs}, d, js, f, gs})((q, (Equal.trans(MC(), Ss.Tail.call(Fl.State{k, y, fs}), Ss.Tail.call(a), Some{d}, Equal.sym(MC(), Ss.Tail.call(a), Ss.Tail.call(Fl.State{k, y, fs}), z), (%i : {Ss.Tail.call(_) == Some{d} : MC()}; c)), j)))

def like.tells(a: V.Ask, +m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +ks: P.Fs(), +q: Ac.Sees(c, hs), +s: A.Same(hs, e, u), l: V.Live(1n+m, bs, P.At(c, u, Nil{}, Con{g, ks}))) -> V.Tells(bs, P.At(c, e, Nil{}, Con{g, ks}), a, +f => +gs => Goes(m, bs, f, gs)):
  match a:
    case V.Ask.wrong{+n}:
      +w => like.never(n, bs, P.At(c, e, Nil{}, Con{g, ks}), P.At(c, u, Nil{}, Con{g, ks}), Pr.pair(bs, n, c, e, hs, Nil{}, q)(e)(A.same.refl(hs, e))(u)(s)(g)(ks), w, never(1n+m, bs, P.At(c, u, Nil{}, Con{g, ks}), l))
    case V.Ask.waits{+n, +v, +d, +js, +f, +gs}:
      +w => like.ask(m, n, bs, P.At(c, e, Nil{}, Con{g, ks}), P.At(c, u, Nil{}, Con{g, ks}), Pr.pair(bs, n, c, e, hs, Nil{}, q)(e)(A.same.refl(hs, e))(u)(s)(g)(ks), v, d, js, f, gs, w, l)

# LEMMA: a call goes on right with any values in its holes, when it does with some
def like(k: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +ks: P.Fs(), +q: Ac.Sees(c, hs), +s: A.Same(hs, e, u), l: V.Live(k, bs, P.At(c, u, Nil{}, Con{g, ks}))) -> V.Live(k, bs, P.At(c, e, Nil{}, Con{g, ks})):
  match k:
    case 0n:
      +n => +w => like.never(n, bs, P.At(c, e, Nil{}, Con{g, ks}), P.At(c, u, Nil{}, Con{g, ks}), Pr.pair(bs, n, c, e, hs, Nil{}, q)(e)(A.same.refl(hs, e))(u)(s)(g)(ks), w, l)
    case 1n+(+m):
      +a => like.tells(a, m, bs, c, e, u, hs, g, ks, q, s, l)

# The frame of an offer that gets a value
# ---------------------------------------

# k is of the same block as g, and has as many values
def Fits(g: Fl.Frame, k: Fl.Frame) -> Data:
  match g k:
    case Fl.Frame{+f, +vs} Fl.Frame{+h, +ws}:
      Gc.And({f == h : Nt.Fn}, {1n+Fl.Val.length(ws) == 1n+Fl.Val.length(vs) : Nat})

# the call beside of o goes on right on some frames
def Got(+j: Nat, +bs: P.Bls(), +o: T.Offer) -> Type:
  Sigma<Fl.Frame, k => Sigma<P.Fs(), ks => Fits(I.frame(T.Offer.beside(o)), k) & V.Live(j, bs, Nc.Beside.start(T.Offer.beside(o), Nc.Beside.values(T.Offer.beside(o)), Con{k, ks}))>>

def got.like(+j: Nat, b: Nc.Beside, r: Nc.Beside, +bs: P.Bls(), +f: Fl.Frame, +gs: P.Fs(), +free: Cc.Free(b), l: Nc.Beside.is_like(b, r), h: V.Live(j, bs, Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, gs)))) -> Got(j, bs, T.Offer{f, b}):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +g1, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+i, +ws}, +g2, +js2}:
      (+cd, (_, (+gi, (_, (s, (+n2, _)))))) = l
      (Fl.Frame{i, ws}, (P.On(js2, gs), ((gi, Equal.sym(Nat, 1n+Fl.Val.length(vs), 1n+Fl.Val.length(ws), n2)),
        like(j, bs, c, e, u, hs, Fl.Frame{i, ws}, P.On(js2, gs), free, A.same.of(hs, e, u, s), (%Equal.sym(Fl.Code, c, d, cd) : V.Live(j, bs, P.At(_, u, Nil{}, Con{Fl.Frame{i, ws}, P.On(js2, gs)})); h)))))

def got.needed(+j: Nat, +bs: P.Bls(), +f: Fl.Frame, +b: Nc.Beside, +r: Nc.Beside, +x: Fl.Val, +gs: P.Fs(), +free: Cc.Free(b), l: Nc.Beside.is_like(b, r), h: V.Live(j, bs, Fl.Step.ret(bs, x, Con{f, gs})), w: Fo.Needed(bs, f, x, b, r, gs)) -> Got(j, bs, T.Offer{f, b}):
  (s, _) = w
  got.like(j, b, r, bs, f, gs, free, l, live.to(j, bs, Fl.Step.ret(bs, x, Con{f, gs}), Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, gs)), ev.of(bs, Fl.Step.ret(bs, x, Con{f, gs}), Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, gs)), s), h))

def comes.not(+bs: P.Bls(), +t: Fl.Step, l: V.Never(bs, t), w: T.Comes(bs, t, Fl.Step.wrong{})) -> Empty:
  (+n, +e) = w
  l(n)(e)

def got.or(+j: Nat, +k: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +gs: P.Fs(), +free: Cc.Free(b), h: V.Live(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, gs})), o: Cc.Ends(k, bs, [0n], b, f, vs, x)) -> Got(j, bs, T.Offer{Fl.Frame{f, vs}, b}):
  match o:
    case Inl{Tuple{_, w}}:
      Empty.absurd(Got(j, bs, T.Offer{Fl.Frame{f, vs}, b}), comes.not(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, gs}), never(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, gs}), h), w(gs)))
    case Inr{Tuple{+r, Tuple{_, Tuple{l, w}}}}:
      got.needed(j, bs, Fl.Frame{f, vs}, b, r, x, gs, free, l, h, w(gs))

# LEMMA: the frame of an offer goes on right with x. Then so does the call beside, with holes
def got(o: T.Offer, +j: Nat, +bs: P.Bls(), +x: Fl.Val, +gs: P.Fs(), +fine: G.Fine(bs, o), h: V.Live(j, bs, Fl.Step.ret(bs, x, Con{T.Offer.frame(o), gs}))) -> Got(j, bs, o):
  match o:
    case T.Offer{Fl.Frame{+f, +vs}, +b}:
      (+k, +found) = fine
      got.or(j, k, bs, f, vs, b, x, gs, Cc.find.free(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, Nil{}}), [0n], b, found), h, got.ends(Nc.Beside.is_one(bs, b), k, bs, f, vs, b, x, Cc.found.needs(bs, k, [0n], f, vs, Fl.Val.opq{}, b, found)))

def got.val(+j: Nat, +bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +fine: G.Fine(bs, o), h: Sigma<Fl.Val, y => V.Live(j, bs, Fl.Step.ret(bs, y, Con{T.Offer.frame(o), gs}))>) -> Got(j, bs, o):
  (+y, l) = h
  got(o, j, bs, y, gs, fine, l)

# A frame that waits in the call beside waits there on other frames too
# ---------------------------------------------------------------------

def over.some(m: MC(), +fs: P.Fs(), +d: Ss.Call, h: {Lp.Over(m, fs) == Some{d} : MC()}) -> Hp.Ex(Ss.Call, c => {m == Some{c} : MC()}):
  match m:
    case Some{+c}:
      (c, {==})
    case None{}:
      K.ft(Hp.Ex(Ss.Call, c => {None{} == Some{c} : MC()}), Equal.cong(MC(), Bool, z => Lp.is_none(z), None{}, Some{d}, h))

def stop.at(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +n: Nat, +c1: Fl.Code, +e1: Fl.Val, +js: P.Fs(), +f: Fl.Frame, +hs: P.Fs(), +k: P.Fs(), +q: {Fl.State.run(n, bs, P.At(c, e, Nil{}, k)) == P.At(c1, e1, P.On(js, Con{f, hs}), k) : Fl.Step}, h: Hp.Ex(Ss.Call, d => {Ss.Tail.call(Fl.State{c1, e1, P.On(js, Con{f, hs})}) == Some{d} : MC()})) ->
  Hp.Ex(Fl.State, u => Hp.Ex(Ss.Call, d => V.Stops(bs, P.At(c, e, Nil{}, k), n, u, d, js, f, P.On(hs, k)))):
  (+d, +w) = h
  +u = {Fl.State{c1, e1, P.On(P.On(js, Con{f, hs}), k)} : Fl.State}
  +t = {Equal.trans(MC(), Ss.Tail.call(u), Lp.Over(Ss.Tail.call(Fl.State{c1, e1, P.On(js, Con{f, hs})}), k), Some{L.Call.over(d, k)}, Lp.tail.over(c1, e1, P.On(js, Con{f, hs}), k), (%Equal.sym(MC(), Ss.Tail.call(Fl.State{c1, e1, P.On(js, Con{f, hs})}), Some{d}, w) : {Lp.Over(_, k) == Some{L.Call.over(d, k)} : MC()}; {==})) : {Ss.Tail.call(u) == Some{L.Call.over(d, k)} : MC()}}
  (u, (L.Call.over(d, k), (q, (t, Equal.trans(P.Fs(), T.Call.frames(L.Call.over(d, k)), P.On(P.On(js, Con{f, hs}), k), P.On(js, Con{f, P.On(hs, k)}), B.tail.frames(u, L.Call.over(d, k), t), P.on.on(js, Con{f, hs}, k))))))

def stop.other(u: Fl.State, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +n: Nat, +d: Ss.Call, +js: P.Fs(), +f: Fl.Frame, +hs: P.Fs(), +g: Fl.Frame, +us: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +w: V.Stops(bs, P.At(c, e, Nil{}, Con{g, us}), n, u, d, js, f, P.On(hs, Con{g, us})), +a: Ss.Above(n, bs, P.At(c, e, Nil{}, Con{g, us}), Con{g, us})) ->
  Hp.Ex(Fl.State, v => Hp.Ex(Ss.Call, z => V.Stops(bs, P.At(c, e, Nil{}, Con{k, ks}), n, v, z, js, f, P.On(hs, Con{k, ks})))):
  match u:
    case Fl.State{+c1, +e1, +fs}:
      (+q, (+t, +j)) = w
      +es = {Equal.trans(P.Fs(), fs, P.On(js, Con{f, P.On(hs, Con{g, us})}), P.On(P.On(js, Con{f, hs}), Con{g, us}), Equal.trans(P.Fs(), fs, T.Call.frames(d), P.On(js, Con{f, P.On(hs, Con{g, us})}), Equal.sym(P.Fs(), T.Call.frames(d), fs, B.tail.frames(Fl.State{c1, e1, fs}, d, t)), j),
        Equal.sym(P.Fs(), P.On(P.On(js, Con{f, hs}), Con{g, us}), P.On(js, Con{f, P.On(hs, Con{g, us})}), P.on.on(js, Con{f, hs}, Con{g, us}))) : {fs == P.On(P.On(js, Con{f, hs}), Con{g, us}) : P.Fs()}}
      +q1 = {(%es : {Fl.State.run(n, bs, P.At(c, e, Nil{}, Con{g, us})) == Fl.Step.next{Fl.State{c1, e1, _}} : Fl.Step}; q) : {Fl.State.run(n, bs, P.At(c, e, Nil{}, Con{g, us})) == P.At(c1, e1, P.On(js, Con{f, hs}), Con{g, us}) : Fl.Step}}
      +t1 = {(%es : {Ss.Tail.call(Fl.State{c1, e1, _}) == Some{d} : MC()}; t) : {Ss.Tail.call(Fl.State{c1, e1, P.On(P.On(js, Con{f, hs}), Con{g, us})}) == Some{d} : MC()}}
      stop.at(bs, c, e, n, c1, e1, js, f, hs, Con{k, ks}, Lp.all(n, bs, Ex.Out.on{c, e, Nil{}}, c1, e1, P.On(js, Con{f, hs}), g, us, a, q1, k, ks),
        over.some(Ss.Tail.call(Fl.State{c1, e1, P.On(js, Con{f, hs})}), Con{g, us}, d, (%Lp.tail.over(c1, e1, P.On(js, Con{f, hs}), Con{g, us}) : {_ == Some{d} : MC()}; t1)))

def ask.at(+j: Nat, +bs: P.Bls(), +t: Fl.Step, +n: Nat, +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), l: V.Live(1n+j, bs, t), h: Hp.Ex(Fl.State, u => Hp.Ex(Ss.Call, d => V.Stops(bs, t, n, u, d, js, f, gs)))) -> Sigma<Fl.Val, y => V.Live(j, bs, Fl.Step.ret(bs, y, Con{f, gs}))>:
  (+u, (+d, +s)) = h
  l(V.Ask.waits{n, u, d, js, f, gs})(s)

def inner(r: Nc.Beside, +j: Nat, +bs: P.Bls(), +fs: P.Fs(), +o: T.Offer, +fine: G.Fine(bs, o), +w: V.Waits.above(bs, T.Beside.go(r, fs), Nc.Beside.frames(r, fs), T.Offer.frame(o)), +k: Fl.Frame, +ks: P.Fs(), l: V.Live(1n+j, bs, Nc.Beside.start(r, Nc.Beside.values(r), Con{k, ks}))) -> Got(j, bs, o):
  match r:
    case Nc.Beside{+c, +e, _, +g, _, +zs}:
      (+n, (+u, (+d, (+js, (+hs, (+s, +a)))))) = w
      got.val(j, bs, o, P.On(hs, Con{k, ks}), fine, ask.at(j, bs, P.At(c, e, Nil{}, Con{k, ks}), n, js, T.Offer.frame(o), P.On(hs, Con{k, ks}), l, stop.other(u, bs, c, e, n, d, js, T.Offer.frame(o), hs, g, P.On(zs, fs), k, ks, s, a)))

def inner.of(+u: T.Offer, +j: Nat, +bs: P.Bls(), +fs: P.Fs(), +o: T.Offer, +fine: G.Fine(bs, o), +w: V.Waits.above(bs, T.Beside.go(T.Offer.beside(u), fs), Nc.Beside.frames(T.Offer.beside(u), fs), T.Offer.frame(o)), g: Got(1n+j, bs, u)) -> Got(j, bs, o):
  (+k, (+ks, (_, l))) = g
  inner(T.Offer.beside(u), j, bs, fs, o, fine, w, k, ks, l)

# Each offer of the program
# -------------------------

# how far the program must be Live, for j more after k offers
def Need(k: Nat, j: Nat) -> Nat:
  match k:
    case 0n:
      1n+j
    case 1n+m:
      Need(m, 1n+j)

def real(k: Nat, +j: Nat, +bs: P.Bls(), +s: Fl.Step, +o: T.Offer, +h: V.Is.real(k, bs, s, o), l: V.Live(Need(k, j), bs, s)) -> Got(j, bs, o):
  match k:
    case 0n:
      (+f, (+n, (+u, (+d, (+js, (+gs, +w)))))) = h
      got.val(j, bs, o, gs, f, ask.at(j, bs, s, n, js, T.Offer.frame(o), gs, l, (u, (d, w))))
    case 1n+(+m):
      (+f, (+u, (+fs, (+r, +w)))) = h
      inner.of(u, j, bs, fs, o, f, w, real(m, 1n+j, bs, s, u, r, l))

def real.of(+bs: P.Bls(), +s: Fl.Step, +o: T.Offer, +h: V.Real(bs, s, o), l: @+k: Nat -> V.Live(k, bs, s)) -> Got(0n, bs, o):
  (+k, +r) = h
  real(k, 0n, bs, s, o, r, l(Need(k, 0n)))

# The frame of the call beside
# ----------------------------

def takes.start(ok: Bool, +bs: P.Bls(), +c: Fl.Code, +vs: Fl.Val, +ws: Fl.Val, +fs: P.Fs(), n: V.Never(bs, Fl.Step.start(ok, c, vs, fs))) -> {Rf.is_next(Fl.Step.start(ok, c, ws, Nil{})) == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, n(0n)({==}))

def takes.enter(b: Maybe<&2, Fl.Block>, +bs: P.Bls(), +vs: Fl.Val, +ws: Fl.Val, +fs: P.Fs(), +l: {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}, n: V.Never(bs, Fl.Step.enter(b, Fl.Way.frame{}, vs, fs))) -> {Rf.is_next(Fl.Step.enter(b, Fl.Way.frame{}, ws, Nil{})) == True{} : Bool}:
  match b:
    case Some{Fl.Block{_, +w, +i, +c}}:
      %l : {Rf.is_next(Fl.Step.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(i, _), c, ws, Nil{})) == True{} : Bool}
      takes.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(i, Fl.Val.length(vs)), bs, c, vs, ws, fs, n)
    case None{}:
      Empty.absurd({False{} == True{} : Bool}, n(0n)({==}))

def takes.fits(g: Fl.Frame, k: Fl.Frame, +bs: P.Bls(), +z: Fl.Val, +ks: P.Fs(), h: Fits(g, k), n: V.Never(bs, Fl.Step.ret(bs, z, Con{k, ks}))) -> Next(bs, g):
  match g k:
    case Fl.Frame{+f, +vs} Fl.Frame{+i, +ws}:
      (+e, +l) = h
      %Equal.sym(Nt.Fn, f, i, e) : {Rf.is_next(Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{_, vs}])) == True{} : Bool}
      takes.enter(Fl.Block.find(bs, i), bs, Fl.Val.con{z, ws}, Fl.Val.con{Fl.Val.opq{}, vs}, ks, l, n)

def is_stuck(t: Fl.Step) -> Bool:
  match t:
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

def start.stuck(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: P.Fs()) -> {is_stuck(Fl.Step.start(ok, c, vs, fs)) == False{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def enter.stuck(b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: P.Fs()) -> {is_stuck(Fl.Step.enter(b, Fl.Way.frame{}, vs, fs)) == False{} : Bool}:
  match b:
    case Some{Fl.Block{_, +w, +i, +c}}:
      start.stuck(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(i, Fl.Val.length(vs)), c, vs, fs)
    case None{}:
      {==}

def ret.stuck(g: Fl.Frame, +bs: P.Bls(), +y: Fl.Val, +fs: P.Fs()) -> {is_stuck(Fl.Step.ret(bs, y, Con{g, fs})) == False{} : Bool}:
  match g:
    case Fl.Frame{+f, +vs}:
      enter.stuck(Fl.Block.find(bs, f), Fl.Val.con{y, vs}, fs)

# a run that has ended is at its end later too
def run.past(+m: Nat, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +z: Fl.Step, +l: A.T(Nat.is_le(m, n)), +e: {Fl.State.run(m, bs, s) == z : Fl.Step}, +x: {Rf.is_next(z) == False{} : Bool}) -> {Fl.State.run(n, bs, s) == z : Fl.Step}:
  %K.le.sub(m, n, l) : {Fl.State.run(_, bs, s) == z : Fl.Step}
  run.on(m, Nat.sub(n, m), bs, s, z, z, e, Rf.run.end(Nat.sub(n, m), bs, z, x))

def takes.at(st: Nc.Stage, +m: Nat, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +y: Fl.Val, +g: Fl.Frame, +us: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +fit: Fits(g, k), +a: A.T(Nc.Stage.is_after(st, m, n)), hs: Nc.Stage.holds(st, bs, Con{g, us}, Fl.State.run(m, bs, s)),
  ht: Nc.Stage.holds(st, bs, Con{k, ks}, Fl.State.run(m, bs, t)), +e: {Fl.State.run(n, bs, s) == Fl.Step.ret(bs, y, Con{g, us}) : Fl.Step}, l: V.Never(bs, t)) -> Next(bs, g):
  match st:
    case Nc.Stage.more{}:
      Cc.more.not(Next(bs, g), bs, Fl.State.run(m, bs, s), y, g, us, hs, (%Equal.sym(Nat, m, n, K.eq.nat(m, n, a)) : {Fl.State.run(_, bs, s) == Fl.Step.ret(bs, y, Con{g, us}) : Fl.Step}; e))
    case Nc.Stage.back{+z}:
      takes.fits(g, k, bs, z, ks, fit, never.to(m, bs, t, Fl.Step.ret(bs, z, Con{k, ks}), ht, l))
    case Nc.Stage.stuck{}:
      K.ft(Next(bs, g), Equal.trans(Bool, True{}, is_stuck(Fl.Step.ret(bs, y, Con{g, us})), False{}, Equal.cong(Fl.Step, Bool, z => is_stuck(z), Fl.Step.stuck{}, Fl.Step.ret(bs, y, Con{g, us}),
        Equal.trans(Fl.Step, Fl.Step.stuck{}, Fl.State.run(n, bs, s), Fl.Step.ret(bs, y, Con{g, us}), Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.Step.stuck{}, run.past(m, n, bs, s, Fl.Step.stuck{}, a, hs, {==})), e)), ret.stuck(g, bs, y, us)))
    case Nc.Stage.wrong{}:
      Empty.absurd(Next(bs, g), l(m)(ht))

def takes(r: Nc.Beside, +bs: P.Bls(), +fs: P.Fs(), +y: Fl.Val, +k: Fl.Frame, +ks: P.Fs(), +fit: Fits(I.frame(r), k), l: V.Never(bs, Nc.Beside.start(r, Nc.Beside.values(r), Con{k, ks})), w: T.Comes(bs, T.Beside.go(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)))) -> Next(bs, I.frame(r)):
  match r:
    case Nc.Beside{+c, +e, _, +g, _, +zs}:
      (+n, +q) = w
      takes.at(Cc.stage.of(bs, n, c, e, Nil{}, Nil{}, On.one(bs, n, c, e, Nil{}, Nil{}, On.sees.nil(c))), Cc.stage.steps(bs, n, c, e, Nil{}, Nil{}, On.one(bs, n, c, e, Nil{}, Nil{}, On.sees.nil(c))), n, bs, P.At(c, e, Nil{}, Con{g, P.On(zs, fs)}), P.At(c, e, Nil{}, Con{k, ks}), y, g, P.On(zs, fs), k, ks, fit,
        Cc.stage.after(bs, n, c, e, Nil{}, Nil{}, On.one(bs, n, c, e, Nil{}, Nil{}, On.sees.nil(c))), Cc.stage.at(bs, n, c, e, Nil{}, Nil{}, On.one(bs, n, c, e, Nil{}, Nil{}, On.sees.nil(c)), e, A.same.refl(Nil{}, e), g, P.On(zs, fs)),
        Cc.stage.at(bs, n, c, e, Nil{}, Nil{}, On.one(bs, n, c, e, Nil{}, Nil{}, On.sees.nil(c)), e, A.same.refl(Nil{}, e), k, ks), q, l)

# The law
# -------

def wrong.not(+bs: P.Bls(), +o: T.Offer, g: Got(0n, bs, o), w: Fo.Beside.is_wrong(bs, T.Offer.beside(o))) -> Empty:
  (+k, (+ks, (_, l))) = g
  comes.not(bs, Nc.Beside.start(T.Offer.beside(o), Nc.Beside.values(T.Offer.beside(o)), Con{k, ks}), l, w(k, ks))

def takes.of(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +y: Fl.Val, g: Got(0n, bs, o), w: T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)))) -> Wr.Takes(bs, o):
  (+k, (+ks, (+fit, l))) = g
  takes(T.Offer.beside(o), bs, fs, y, k, ks, fit, l, w)

# The block of a frame that waits
# -------------------------------

def known.of(m: Maybe<&2, Fl.Block>, +bs: P.Bls(), +vs: Fl.Val, +fs: P.Fs(), n: V.Never(bs, Fl.Step.enter(m, Fl.Way.frame{}, vs, fs))) -> Hp.Ex(Fl.Block, b => {m == Some{b} : Maybe<&2, Fl.Block>}):
  match m:
    case Some{+b}:
      (b, {==})
    case None{}:
      Empty.absurd(Hp.Ex(Fl.Block, b => {None{} == Some{b} : Maybe<&2, Fl.Block>}), n(0n)({==}))

def known(f: Fl.Frame, +bs: P.Bls(), +gs: P.Fs(), h: Sigma<Fl.Val, y => V.Live(0n, bs, Fl.Step.ret(bs, y, Con{f, gs}))>) -> V.Known(bs, f):
  match f:
    case Fl.Frame{+g, +vs}:
      (+y, l) = h
      known.of(Fl.Block.find(bs, g), bs, Fl.Val.con{y, vs}, gs, l)

def known.in(r: Nc.Beside, +bs: P.Bls(), +fs: P.Fs(), +f: Fl.Frame, +w: V.Waits.above(bs, T.Beside.go(r, fs), Nc.Beside.frames(r, fs), f), +k: Fl.Frame, +ks: P.Fs(), l: V.Live(1n, bs, Nc.Beside.start(r, Nc.Beside.values(r), Con{k, ks}))) -> V.Known(bs, f):
  match r:
    case Nc.Beside{+c, +e, _, +g, _, +zs}:
      (+n, (+u, (+d, (+js, (+hs, (+s, +a)))))) = w
      known(f, bs, P.On(hs, Con{k, ks}), ask.at(0n, bs, P.At(c, e, Nil{}, Con{k, ks}), n, js, f, P.On(hs, Con{k, ks}), l, stop.other(u, bs, c, e, n, d, js, f, hs, g, P.On(zs, fs), k, ks, s, a)))

def known.got(+u: T.Offer, +bs: P.Bls(), +fs: P.Fs(), +f: Fl.Frame, +w: V.Waits.above(bs, T.Beside.go(T.Offer.beside(u), fs), Nc.Beside.frames(T.Offer.beside(u), fs), f), g: Got(1n, bs, u)) -> V.Known(bs, f):
  (+k, (+ks, (_, l))) = g
  known.in(T.Offer.beside(u), bs, fs, f, w, k, ks, l)

def waited.known(+bs: P.Bls(), +s: Fl.Step, +f: Fl.Frame, l: @+k: Nat -> V.Live(k, bs, s), w: V.Waited(bs, s, f)) -> V.Known(bs, f):
  match w:
    case Inl{Tuple{+n, Tuple{+u, Tuple{+d, Tuple{+js, Tuple{+gs, +z}}}}}}:
      known(f, bs, gs, ask.at(0n, bs, s, n, js, f, gs, l(1n), (u, (d, z))))
    case Inr{Tuple{+u, Tuple{+fs, Tuple{Tuple{+k, +r}, +z}}}}:
      known.got(u, bs, fs, f, z, real(k, 1n, bs, s, u, r, l(Need(k, 1n))))

# LEMMA: a turn that is Live is right
def live.right() -> V.Live.right():
  +bs => +s => a => b => c => (a(0n), (+o => +r => w => wrong.not(bs, o, real.of(bs, s, o, r, b), w), +o => +fs => +y => +r => w => takes.of(bs, o, fs, y, real.of(bs, s, o, r, c), w)))

def knows.all(fs: P.Fs(), +bs: P.Bls(), +s: Fl.Step, l: V.Lives(List.length(&2, Fl.Frame, fs), bs, s), w: V.Waited.all(bs, s, fs)) -> V.Known.all(bs, fs):
  match fs l w:
    case Nil{} _ _:
      Unit{}
    case Con{+f, more} Tuple{l, ls} Tuple{+a, +as}:
      (waited.known(bs, s, f, l, a), knows.all(more, bs, s, ls, as))

# LEMMA: and it has the block of each frame that waits
def live.knows() -> V.Live.knows():
  +bs => +s => l => +fs => w => knows.all(fs, bs, s, l(List.length(&2, Fl.Frame, fs)), w)
