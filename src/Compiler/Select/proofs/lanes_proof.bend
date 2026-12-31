# lanes: the run of one lane goes where the lanes go
# ==================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Native/proofs/alike.bend as A
import ../../Native/proofs/calls.bend as Cc
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_mem.bend as M
import ./run_flow.bend as Rf
import ./sim_spec.bend as Ss
import ./lanes_spec.bend as L
import ./lanes_calls.bend as C
import ./lanes_frames.bend as Fr
import ./lanes_fork.bend as F

def At(+bs: C.Bls(), +c: Ss.Call, +gs: Fr.Fs()) -> Fl.Step:
  Ss.Call.step(bs, L.Call.over(c, gs))

# Single steps
# ------------

def hop(+bs: C.Bls(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +base: Fr.Fs(), h: L.Goes(bs, i, L.Call.bare(c), d, Fr.On(L.Call.frames(c), base)), +gs: Fr.Fs(), l: C.Like(gs, base)) ->
  {L.Step.is_next(Fl.State.run(i, bs, At(bs, c, gs))) == True{} : Bool} & {Fl.State.run(1n+i, bs, At(bs, c, gs)) == At(bs, L.Call.over(d, L.Call.frames(c)), gs) : Fl.Step}:
  %C.bare.on(c, gs) : {L.Step.is_next(Fl.State.run(i, bs, Ss.Call.step(bs, _))) == True{} : Bool} & {Fl.State.run(1n+i, bs, Ss.Call.step(bs, _)) == At(bs, L.Call.over(d, L.Call.frames(c)), gs) : Fl.Step}
  %Equal.sym(Ss.Call, L.Call.over(L.Call.over(d, L.Call.frames(c)), gs), L.Call.over(d, Fr.On(L.Call.frames(c), gs)), C.over.over(d, L.Call.frames(c), gs)) :
    {L.Step.is_next(Fl.State.run(i, bs, At(bs, L.Call.bare(c), Fr.On(L.Call.frames(c), gs)))) == True{} : Bool} & {Fl.State.run(1n+i, bs, At(bs, L.Call.bare(c), Fr.On(L.Call.frames(c), gs))) == Ss.Call.step(bs, _) : Fl.Step}
  h(Fr.On(L.Call.frames(c), gs), C.like.on(L.Call.frames(c), gs, base, l))

def back.step(+bs: C.Bls(), +x: Fl.Val, +fr: Fl.Frame, +fs: Fr.Fs(), +gs: Fr.Fs()) -> {At(bs, Ss.Give.call(x, Con{fr, fs}), gs) == Fl.Step.ret(bs, x, Con{fr, Fr.On(fs, gs)}) : Fl.Step}:
  %Equal.sym(Ss.Call, L.Call.over(Ss.Give.call(x, Con{fr, fs}), gs), Ss.Give.call(x, Con{fr, Fr.On(fs, gs)}), C.give.on(x, Con{fr, fs}, gs)) : {Ss.Call.step(bs, _) == Fl.Step.ret(bs, x, Con{fr, Fr.On(fs, gs)}) : Fl.Step}
  C.give.step(bs, x, Con{fr, Fr.On(fs, gs)})

def next.step(+bs: C.Bls(), +y: Fl.Val, +r: Nc.Beside, +fs: Fr.Fs(), +gs: Fr.Fs()) -> {Fl.Step.ret(bs, y, Nc.Beside.frames(r, Fr.On(fs, gs))) == At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs) : Fl.Step}:
  %Equal.sym(Ss.Call, L.Call.over(Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), Ss.Give.call(y, Fr.On(Nc.Beside.frames(r, fs), gs)), C.give.on(y, Nc.Beside.frames(r, fs), gs)) :
    {Fl.Step.ret(bs, y, Nc.Beside.frames(r, Fr.On(fs, gs))) == Ss.Call.step(bs, _) : Fl.Step}
  %C.beside.on(r, fs, gs) : {Fl.Step.ret(bs, y, _) == Ss.Call.step(bs, Ss.Give.call(y, Fr.On(Nc.Beside.frames(r, fs), gs))) : Fl.Step}
  Equal.sym(Fl.Step, Ss.Call.step(bs, Ss.Give.call(y, Fr.On(Nc.Beside.frames(r, fs), gs))), Fl.Step.ret(bs, y, Fr.On(Nc.Beside.frames(r, fs), gs)), C.give.step(bs, y, Fr.On(Nc.Beside.frames(r, fs), gs)))

def late.step(+bs: C.Bls(), +e: Ss.Call, +r: Nc.Beside, +fs: Fr.Fs(), +gs: Fr.Fs()) -> {At(bs, L.Call.over(e, Nc.Beside.frames(r, fs)), gs) == Ss.Call.step(bs, L.Call.over(e, Nc.Beside.frames(r, Fr.On(fs, gs)))) : Fl.Step}:
  %Equal.sym(Ss.Call, L.Call.over(L.Call.over(e, Nc.Beside.frames(r, fs)), gs), L.Call.over(e, Fr.On(Nc.Beside.frames(r, fs), gs)), C.over.over(e, Nc.Beside.frames(r, fs), gs)) :
    {Ss.Call.step(bs, _) == Ss.Call.step(bs, L.Call.over(e, Nc.Beside.frames(r, Fr.On(fs, gs)))) : Fl.Step}
  %C.beside.on(r, fs, gs) : {Ss.Call.step(bs, L.Call.over(e, Fr.On(Nc.Beside.frames(r, fs), gs))) == Ss.Call.step(bs, L.Call.over(e, _)) : Fl.Step}
  {==}

# Where a lane goes
# -----------------

def second(+bs: C.Bls(), +i: Nat, -s: Fl.Step, -t: Fl.Step, h: {L.Step.is_next(Fl.State.run(i, bs, s)) == True{} : Bool} & {Fl.State.run(1n+i, bs, s) == t : Fl.Step}) -> C.Reaches(bs, s, t):
  (_, e) = h
  (1n+i, e)

def hop.reaches(+bs: C.Bls(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +base: Fr.Fs(), h: L.Goes(bs, i, L.Call.bare(c), d, Fr.On(L.Call.frames(c), base)), +gs: Fr.Fs(), l: C.Like(gs, base)) ->
  C.Reaches(bs, At(bs, c, gs), At(bs, L.Call.over(d, L.Call.frames(c)), gs)):
  second(bs, i, At(bs, c, gs), At(bs, L.Call.over(d, L.Call.frames(c)), gs), hop(bs, i, c, d, base, h, gs, l))

def both.ways(+bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, h: C.Reaches(bs, s, t) & C.Reaches(bs, t, u)) -> C.Reaches(bs, s, u):
  (a, b) = h
  Cc.chain(bs, s, t, u, a, b)

def kept.go(+bs: C.Bls(), +i: Nat, +c: Ss.Call, +c0: Ss.Call, +d: Ss.Call, +base: Fr.Fs(), h: L.Goes(bs, i, L.Call.bare(c0), d, Fr.On(L.Call.frames(c0), base)), g: F.Kept(bs, c, c0, base)) ->
  F.Kept(bs, c, L.Call.over(d, L.Call.frames(c0)), base):
  match g:
    case Inl{w}:
      Inl{w}
    case Inr{k}:
      Inr{+gs => +l => Cc.chain(bs, At(bs, c, gs), At(bs, c0, gs), At(bs, L.Call.over(d, L.Call.frames(c0)), gs), k(gs, l), hop.reaches(bs, i, c0, d, base, h, gs, l))}

def kept.or(+bs: C.Bls(), +c: Ss.Call, +fr: Fl.Frame, +x: Fl.Val, +fs: Fr.Fs(), +r: Nc.Beside, +y: Fl.Val, +base: Fr.Fs(), g: F.Kept(bs, c, Ss.Give.call(x, Con{fr, fs}), base), o: F.Owned(bs, fr, x, r, y)) ->
  F.Kept(bs, c, Ss.Give.call(y, Nc.Beside.frames(r, fs)), base):
  match g o:
    case Inl{w} _:
      Inl{w}
    case Inr{k1} Inl{w}:
      Inl{+gs => l => Cc.chain(bs, At(bs, c, gs), At(bs, Ss.Give.call(x, Con{fr, fs}), gs), Fl.Step.wrong{}, k1(gs, l),
        C.reaches.from(bs, At(bs, Ss.Give.call(x, Con{fr, fs}), gs), Fl.Step.ret(bs, x, Con{fr, Fr.On(fs, gs)}), Fl.Step.wrong{}, back.step(bs, x, fr, fs, gs), w(Fr.On(fs, gs))))}
    case Inr{k1} Inr{h}:
      Inr{+gs => l => Cc.chain(bs, At(bs, c, gs), At(bs, Ss.Give.call(x, Con{fr, fs}), gs), At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), k1(gs, l),
        C.reaches.from(bs, At(bs, Ss.Give.call(x, Con{fr, fs}), gs), Fl.Step.ret(bs, x, Con{fr, Fr.On(fs, gs)}), At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), back.step(bs, x, fr, fs, gs),
          C.reaches.to(bs, Fl.Step.ret(bs, x, Con{fr, Fr.On(fs, gs)}), Fl.Step.ret(bs, y, Nc.Beside.frames(r, Fr.On(fs, gs))), At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), next.step(bs, y, r, fs, gs),
            both.ways(bs, Fl.Step.ret(bs, x, Con{fr, Fr.On(fs, gs)}), F.Beside.start_of(r, Fr.On(fs, gs)), Fl.Step.ret(bs, y, Nc.Beside.frames(r, Fr.On(fs, gs))), h(Fr.On(fs, gs))))))}

def kept.take(+bs: C.Bls(), +c: Ss.Call, q: L.Fork, +base: Fr.Fs(), g: F.Kept(bs, c, L.Fork.back(q), base), h: F.Kept(bs, L.Fork.first(q), Ss.Call.done{L.Fork.value(q)}, L.Fork.base(q)), f: L.Fork.is(bs, q)) ->
  F.Kept(bs, c, L.Fork.next(q), base):
  match q:
    case L.Fork{+k, +hs, +f0, +vs, +js, +ws, +x, +fs, +b, +r, +d, +e, +y}:
      (like, (+found, (+own, (m, _)))) = f
      kept.or(bs, c, Fl.Frame{f0, ws}, x, fs, r, y, base, g, F.owned(k, bs, hs, f0, vs, ws, x, b, r, d, y, js, like, found, own, m, h))

def kept(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, +bs: C.Bls(), -ns: List<&2, Nt.Fun>, t: L.Trace, -a: L.At, +c: Ss.Call, +base: Fr.Fs(), h: L.Trace.is(Has, bs, ns, t, a, c, base)) ->
  F.Kept(bs, c, L.Trace.call(t, c), base):
  match t:
    case L.Trace.here{}:
      Inr{+gs => l => C.reaches.refl(bs, At(bs, c, gs))}
    case L.Trace.goes{+t0, _, _, +i, +d, _}:
      (h0, (_, (_, (g, _)))) = h
      kept.go(bs, i, c, L.Trace.call(t0, c), d, base, g, kept(Has, bs, ns, t0, a, c, base, h0))
    case L.Trace.stays{+t0, _}:
      (h0, _) = h
      kept(Has, bs, ns, t0, a, c, base, h0)
    case L.Trace.takes{+t0, _, +s, +u, +v, +q, _}:
      (h0, (+e0, (_, (_, (_, (_, (h1, (+e1, (f, _))))))))) = h
      kept.take(bs, c, q, base, (%e0 : F.Kept(bs, c, _, base); kept(Has, bs, ns, t0, a, c, base, h0)),
        (%e1 : F.Kept(bs, L.Fork.first(q), _, L.Fork.base(q)); kept(Has, bs, ns, v, L.Trace.at(u, s), L.Fork.first(q), L.Fork.base(q), h1)), f)

def Gone(+bs: C.Bls(), +c: Ss.Call, +d: Ss.Call) -> Type:
  Either<L.Wrong(bs, c), Sigma<Nat, n => {Fl.State.run(n, bs, Ss.Call.step(bs, c)) == Ss.Call.step(bs, d) : Fl.Step}>>

def gone(+bs: C.Bls(), +c: Ss.Call, +d: Ss.Call, h: F.Kept(bs, c, d, Nil{})) -> Gone(bs, c, d):
  match h:
    case Inl{w}:
      %C.over.nil(c) : Gone(bs, _, d)
      Inl{w(Nil{}, {==})}
    case Inr{g}:
      %C.over.nil(c) : Gone(bs, _, d)
      %C.over.nil(d) : Gone(bs, L.Call.over(c, Nil{}), _)
      Inr{g(Nil{}, {==})}

def L.lanes_go_where_one_lane_goes(Has, bs, ns, t, a, c, runs):
  gone(bs, c, L.Trace.call(t, c), kept(Has, bs, ns, t, a, c, Nil{}, runs))

def answer.at(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, -a: L.At, -d: Ss.Call, -v: Fl.Val, e: {d == Ss.Call.done{v} : Ss.Call}, h: L.At.is(Has, a, L.Call.over(d, Nil{}))) -> L.At.is(Has, a, Ss.Call.done{v}):
  %e : L.At.is(Has, a, L.Call.over(_, Nil{}))
  h

# both facts of a trace
def whole(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, +bs: C.Bls(), -ns: List<&2, Nt.Fun>, t: L.Trace, -a: L.At, +c: Ss.Call, +base: Fr.Fs(), h: L.Trace.is(Has, bs, ns, t, a, c, base)) ->
  L.At.is(Has, L.Trace.at(t, a), L.Call.over(L.Trace.call(t, c), base)) & F.Kept(bs, c, L.Trace.call(t, c), base):
  match t:
    case L.Trace.here{}:
      (h, Inr{+gs => l => C.reaches.refl(bs, At(bs, c, gs))})
    case L.Trace.goes{+t0, _, _, +i, +d, _}:
      (h0, (_, (_, (g, q)))) = h
      (q, kept.go(bs, i, c, L.Trace.call(t0, c), d, base, g, kept(Has, bs, ns, t0, a, c, base, h0)))
    case L.Trace.stays{+t0, _}:
      (h0, q) = h
      (q, kept(Has, bs, ns, t0, a, c, base, h0))
    case L.Trace.takes{+t0, _, +s, +u, +v, +q, _}:
      (h0, (+e0, (_, (_, (_, (_, (h1, (+e1, (f, (p, _)))))))))) = h
      (p, kept.take(bs, c, q, base, (%e0 : F.Kept(bs, c, _, base); kept(Has, bs, ns, t0, a, c, base, h0)),
        (%e1 : F.Kept(bs, L.Fork.first(q), _, L.Fork.base(q)); kept(Has, bs, ns, v, L.Trace.at(u, s), L.Fork.first(q), L.Fork.base(q), h1)), f))

def Answer(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, +bs: C.Bls(), +a: L.At, +c: Ss.Call, +v: Fl.Val) -> Type:
  L.At.is(Has, a, Ss.Call.done{v}) & Gone(bs, c, Ss.Call.done{v})

def answer(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, +bs: C.Bls(), -a: L.At, +c: Ss.Call, +d: Ss.Call, -v: Fl.Val, +e: {d == Ss.Call.done{v} : Ss.Call},
  h: L.At.is(Has, a, L.Call.over(d, Nil{})) & F.Kept(bs, c, d, Nil{})) -> Answer(Has, bs, a, c, v):
  (p, k) = h
  (answer.at(Has, a, d, v, e, p), (%e : Gone(bs, c, _); gone(bs, c, d, k)))

def L.lanes_give_the_answer_of_one_lane(Has, bs, ns, t, a, c, v, runs, ends):
  answer(Has, bs, L.Trace.at(t, a), c, L.Trace.call(t, c), v, ends, whole(Has, bs, ns, t, a, c, Nil{}, runs))
