# lanes: a lane does not run on more often than the run of one lane has steps
# ===========================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Native/proofs/calls.bend as Cc
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_mem.bend as M
import ./run_flow.bend as Rf
import ./sim_spec.bend as Ss
import ./lanes_spec.bend as L
import ./lanes_calls.bend as C
import ./lanes_frames.bend as Fr
import ./lanes_fork.bend as F
import ./lanes_proof.bend as P

def Ended(+bs: C.Bls(), +s: Fl.Step, +n: Nat) -> Data:
  {L.Step.is_end(Fl.State.run(n, bs, s)) == True{} : Bool}

# the run from s ends within m steps. From t on it ends so too, k steps earlier or more
def Left(+bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, +k: Nat, +m: Nat) -> Data:
  Hp.Ex(Nat, j => K.P2(Gc.Le(Nat.add(k, j), m), {Fl.State.run(j, bs, t) == Fl.State.run(m, bs, s) : Fl.Step}))

def left.ended(+bs: C.Bls(), -s: Fl.Step, -t: Fl.Step, +j: Nat, -m: Nat, e: {Fl.State.run(j, bs, t) == Fl.State.run(m, bs, s) : Fl.Step}, h: Ended(bs, s, m)) -> Ended(bs, t, j):
  %Equal.sym(Fl.Step, Fl.State.run(j, bs, t), Fl.State.run(m, bs, s), e) : {L.Step.is_end(_) == True{} : Bool}
  h

# one after the other
def left.on(+bs: C.Bls(), -s: Fl.Step, -t: Fl.Step, -u: Fl.Step, +k: Nat, +i: Nat, +j: Nat, +m: Nat, +a: Gc.Le(Nat.add(k, j), m), +e: {Fl.State.run(j, bs, t) == Fl.State.run(m, bs, s) : Fl.Step}, h: Left(bs, t, u, i, j)) ->
  Left(bs, s, u, Nat.add(k, i), m):
  (+l, (+b, g)) = h
  (l, ((%Equal.sym(Nat, Nat.add(Nat.add(k, i), l), Nat.add(k, Nat.add(i, l)), K.add.assoc(k, i, l)) : Gc.Le(_, m); K.le.trans(Nat.add(k, Nat.add(i, l)), Nat.add(k, j), m, K.le.mono(k, Nat.add(i, l), j, b), a)),
    Equal.trans(Fl.Step, Fl.State.run(l, bs, u), Fl.State.run(j, bs, t), Fl.State.run(m, bs, s), g, e)))

# a step
# ------

def running(-G: Type, +i: Nat, +j: Nat, +bs: C.Bls(), +s: Fl.Step, +le: Gc.Le(j, i), h: {L.Step.is_next(Fl.State.run(i, bs, s)) == True{} : Bool}, +e: Ended(bs, s, j)) -> G:
  +over = {C.end.not_next(Fl.State.run(j, bs, s), e) : {Rf.is_next(Fl.State.run(j, bs, s)) == False{} : Bool}}
  +stay = {Rf.run.stays(j, Nat.sub(i, j), bs, s, over) : {Fl.State.run(Nat.add(j, Nat.sub(i, j)), bs, s) == Fl.State.run(j, bs, s) : Fl.Step}}
  +same = {(%K.le.sub(j, i, le) : {Fl.State.run(_, bs, s) == Fl.State.run(j, bs, s) : Fl.Step}; stay) : {Fl.State.run(i, bs, s) == Fl.State.run(j, bs, s) : Fl.Step}}
  K.ft(G, Equal.trans(Bool, True{}, Rf.is_next(Fl.State.run(j, bs, s)), False{}, Equal.trans(Bool, True{}, L.Step.is_next(Fl.State.run(j, bs, s)), Rf.is_next(Fl.State.run(j, bs, s)),
    Equal.sym(Bool, L.Step.is_next(Fl.State.run(j, bs, s)), True{}, (%same : {L.Step.is_next(_) == True{} : Bool}; h)), C.next.same(Fl.State.run(j, bs, s))), over))

def step.or(+i: Nat, +j: Nat, +bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, h: {L.Step.is_next(Fl.State.run(i, bs, s)) == True{} : Bool}, +e: {Fl.State.run(1n+i, bs, s) == t : Fl.Step}, +d: Ended(bs, s, j),
  o: Gc.Alt(Gc.Le(1n+i, j), Gc.Le(1n+j, 1n+i))) -> Left(bs, s, t, 1n, j):
  match o:
    case Inl{+le}:
      +l = Nat.sub(j, 1n+i)
      +q = {K.le.sub(1n+i, j, le) : {Nat.add(1n+i, l) == j : Nat}}
      (l, ((%q : Gc.Le(1n+l, _); K.le.right(i, l)), (%e : {Fl.State.run(l, bs, _) == Fl.State.run(j, bs, s) : Fl.Step}; %Rf.run.add(1n+i, l, bs, s) : {_ == Fl.State.run(j, bs, s) : Fl.Step};
        %q : {Fl.State.run(Nat.add(1n+i, l), bs, s) == Fl.State.run(_, bs, s) : Fl.Step}; {==})))
    case Inr{+le}:
      running(Left(bs, s, t, 1n, j), i, j, bs, s, le, h, d)

def step.left(+i: Nat, +j: Nat, +bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, h: {L.Step.is_next(Fl.State.run(i, bs, s)) == True{} : Bool} & {Fl.State.run(1n+i, bs, s) == t : Fl.Step}, d: Ended(bs, s, j)) -> Left(bs, s, t, 1n, j):
  (a, e) = h
  step.or(i, j, bs, s, t, a, e, d, M.le.or(1n+i, j))

# what lies ahead
def ahead.left(+j: Nat, +bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, h: C.Reaches(bs, s, t), d: Ended(bs, s, j)) -> Left(bs, s, t, 0n, j):
  (+l, +e) = h
  (j, (K.le.refl(j), (%e : {Fl.State.run(j, bs, _) == Fl.State.run(j, bs, s) : Fl.Step}; %Rf.run.add(l, j, bs, s) : {_ == Fl.State.run(j, bs, s) : Fl.Step};
    %K.add.comm(j, l) : {Fl.State.run(_, bs, s) == Fl.State.run(j, bs, s) : Fl.Step}; Rf.run.stays(j, l, bs, s, C.end.not_next(Fl.State.run(j, bs, s), d)))))

# Traces
# ------

def Counts(+bs: C.Bls(), +c: Ss.Call, +d: Ss.Call, +base: Fr.Fs(), +k: Nat) -> Type:
  @+gs: Fr.Fs() -> C.Like(gs, base) -> @+m: Nat -> Ended(bs, P.At(bs, c, gs), m) -> Left(bs, P.At(bs, c, gs), P.At(bs, d, gs), k, m)

def counts.after(+bs: C.Bls(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, +k: Nat, +i: Nat, +m: Nat, h: Left(bs, s, t, k, m), +d: Ended(bs, s, m), g: @+j: Nat -> Ended(bs, t, j) -> Left(bs, t, u, i, j)) -> Left(bs, s, u, Nat.add(k, i), m):
  (+j, (+a, +e)) = h
  left.on(bs, s, t, u, k, i, j, m, a, e, g(j, left.ended(bs, s, t, j, m, e, d)))

def one.more(+bs: C.Bls(), -s: Fl.Step, -t: Fl.Step, +k: Nat, +m: Nat, h: Left(bs, s, t, Nat.add(k, 1n), m)) -> Left(bs, s, t, 1n+k, m):
  +e = {Equal.trans(Nat, Nat.add(k, 1n), 1n+Nat.add(k, 0n), 1n+k, K.add.succ(k, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(k, 0n), k, K.add.zero(k))) : {Nat.add(k, 1n) == 1n+k : Nat}}
  %e : Left(bs, s, t, _, m)
  h

def no.more(+bs: C.Bls(), -s: Fl.Step, -t: Fl.Step, +k: Nat, +m: Nat, h: Left(bs, s, t, Nat.add(k, 0n), m)) -> Left(bs, s, t, k, m):
  %K.add.zero(k) : Left(bs, s, t, _, m)
  h

def goes.counts(+bs: C.Bls(), +i: Nat, +c: Ss.Call, +c0: Ss.Call, +d: Ss.Call, +base: Fr.Fs(), +k: Nat, h: L.Goes(bs, i, L.Call.bare(c0), d, Fr.On(L.Call.frames(c0), base)), g: Counts(bs, c, c0, base, k)) ->
  Counts(bs, c, L.Call.over(d, L.Call.frames(c0)), base, 1n+k):
  +gs => +l => +m => +e => one.more(bs, P.At(bs, c, gs), P.At(bs, L.Call.over(d, L.Call.frames(c0)), gs), k, m,
    counts.after(bs, P.At(bs, c, gs), P.At(bs, c0, gs), P.At(bs, L.Call.over(d, L.Call.frames(c0)), gs), k, 1n, m, g(gs, l, m, e), e,
      +j => w => step.left(i, j, bs, P.At(bs, c0, gs), P.At(bs, L.Call.over(d, L.Call.frames(c0)), gs), P.hop(bs, i, c0, d, base, h, gs, l), w)))

def Both(+bs: C.Bls(), +x: Fl.Val, +fr: Fl.Frame, +r: Nc.Beside, +y: Fl.Val, +fs: Fr.Fs()) -> Type:
  C.Reaches(bs, Fl.Step.ret(bs, x, Con{fr, fs}), F.Beside.start_of(r, fs)) & C.Reaches(bs, F.Beside.start_of(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)))

def second(+bs: C.Bls(), +x: Fl.Val, +fr: Fl.Frame, +r: Nc.Beside, +y: Fl.Val, +fs: Fr.Fs(), h: Both(bs, x, fr, r, y, fs)) -> C.Reaches(bs, F.Beside.start_of(r, fs), Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs))):
  (_, g) = h
  g

def to.value(+bs: C.Bls(), +fr: Fl.Frame, +x: Fl.Val, +r: Nc.Beside, +e: Ss.Call, +y: Fl.Val, +fs: Fr.Fs(), +gs: Fr.Fs(), +q: Cc.Free(r), m: L.Makes(bs, r, e),
  h: Both(bs, x, fr, r, y, Fr.On(fs, gs))) -> C.Reaches(bs, P.At(bs, L.Call.over(e, Nc.Beside.frames(r, fs)), gs), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs)):
  C.reaches.from(bs, P.At(bs, L.Call.over(e, Nc.Beside.frames(r, fs)), gs), Ss.Call.step(bs, L.Call.over(e, Nc.Beside.frames(r, Fr.On(fs, gs)))), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), P.late.step(bs, e, r, fs, gs),
    C.reaches.to(bs, Ss.Call.step(bs, L.Call.over(e, Nc.Beside.frames(r, Fr.On(fs, gs)))), Fl.Step.ret(bs, y, Nc.Beside.frames(r, Fr.On(fs, gs))), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), P.next.step(bs, y, r, fs, gs),
      F.ahead(bs, r, e, y, Fr.On(fs, gs), q, m, second(bs, x, fr, r, y, Fr.On(fs, gs), h))))

# from the call e on, in the call beside, its value lies ahead; or the run from x on is wrong
def value.left(+bs: C.Bls(), +fr: Fl.Frame, +x: Fl.Val, +fs: Fr.Fs(), +r: Nc.Beside, +e: Ss.Call, +y: Fl.Val, +base: Fr.Fs(), +w: Nat, +q: Cc.Free(r), +gs: Fr.Fs(), +l: C.Like(gs, base), +j: Nat, +d: Ended(bs, P.At(bs, Ss.Give.call(x, Con{fr, fs}), gs), j),
  o: F.Owned(bs, fr, x, r, y), m: L.Makes(bs, r, e), h: Counts(bs, Ss.Give.call(x, Con{fr, fs}), L.Call.over(e, Nc.Beside.frames(r, fs)), base, w)) ->
  Left(bs, P.At(bs, Ss.Give.call(x, Con{fr, fs}), gs), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), w, j):
  match o:
    case Inl{bad}:
      C.end.no_wrong(Left(bs, P.At(bs, Ss.Give.call(x, Con{fr, fs}), gs), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), w, j), bs, P.At(bs, Ss.Give.call(x, Con{fr, fs}), gs), j, d,
        C.reaches.from(bs, P.At(bs, Ss.Give.call(x, Con{fr, fs}), gs), Fl.Step.ret(bs, x, Con{fr, Fr.On(fs, gs)}), Fl.Step.wrong{}, P.back.step(bs, x, fr, fs, gs), bad(Fr.On(fs, gs))))
    case Inr{good}:
      no.more(bs, P.At(bs, Ss.Give.call(x, Con{fr, fs}), gs), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), w, j,
        counts.after(bs, P.At(bs, Ss.Give.call(x, Con{fr, fs}), gs), P.At(bs, L.Call.over(e, Nc.Beside.frames(r, fs)), gs), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), w, 0n, j, h(gs, l, j, d), d,
          +i => z => ahead.left(i, bs, P.At(bs, L.Call.over(e, Nc.Beside.frames(r, fs)), gs), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), to.value(bs, fr, x, r, e, y, fs, gs, q, m, good(Fr.On(fs, gs))), z)))

def takes.counts(+bs: C.Bls(), +c: Ss.Call, q: L.Fork, +base: Fr.Fs(), +k: Nat, +w: Nat, g: Counts(bs, c, L.Fork.back(q), base, k), h: Counts(bs, L.Fork.back(q), L.Fork.late(q), base, w),
  v: F.Kept(bs, L.Fork.first(q), Ss.Call.done{L.Fork.value(q)}, L.Fork.base(q)), f: L.Fork.is(bs, q)) -> Counts(bs, c, L.Fork.next(q), base, Nat.add(k, w)):
  match q:
    case L.Fork{+i, +hs, +f0, +vs, +js, +ws, +x, +fs, +b, +r, +d, +e, +y}:
      (like, (+found, (+own, (m, m2)))) = f
      +gs => +l => +n => +z => counts.after(bs, P.At(bs, c, gs), P.At(bs, Ss.Give.call(x, Con{Fl.Frame{f0, ws}, fs}), gs), P.At(bs, Ss.Give.call(y, Nc.Beside.frames(r, fs)), gs), k, w, n, g(gs, l, n, z), z,
        +j => +u => value.left(bs, Fl.Frame{f0, ws}, x, fs, r, e, y, base, w, Cc.find.free(i, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f0, ws}, Nil{}}), hs, r, own), gs, l, j, u,
          F.owned(i, bs, hs, f0, vs, ws, x, b, r, d, y, js, like, found, own, m, v), m2, h))

def counts(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, +bs: C.Bls(), -ns: List<&2, Nt.Fun>, t: L.Trace, -a: L.At, +c: Ss.Call, +base: Fr.Fs(), h: L.Trace.is(Has, bs, ns, t, a, c, base)) ->
  Counts(bs, c, L.Trace.call(t, c), base, L.Trace.count(t)):
  match t:
    case L.Trace.here{}:
      +gs => l => +m => e => (m, (K.le.refl(m), {==}))
    case L.Trace.goes{+t0, _, _, +i, +d, _}:
      (h0, (_, (_, (g, _)))) = h
      goes.counts(bs, i, c, L.Trace.call(t0, c), d, base, L.Trace.count(t0), g, counts(Has, bs, ns, t0, a, c, base, h0))
    case L.Trace.stays{+t0, _}:
      (h0, _) = h
      counts(Has, bs, ns, t0, a, c, base, h0)
    case L.Trace.takes{+t0, +w, +s, +u, +v, +q, _}:
      (h0, (+e0, (hw, (+ew, (_, (_, (h1, (+e1, (f, _))))))))) = h
      takes.counts(bs, c, q, base, L.Trace.count(t0), L.Trace.count(w), (%e0 : Counts(bs, c, _, base, L.Trace.count(t0)); counts(Has, bs, ns, t0, a, c, base, h0)),
        (%ew : Counts(bs, L.Fork.back(q), _, base, L.Trace.count(w)); counts(Has, bs, ns, w, L.Trace.at(t0, a), L.Fork.back(q), base, hw)),
        (%e1 : F.Kept(bs, L.Fork.first(q), _, L.Fork.base(q)); P.kept(Has, bs, ns, v, L.Trace.at(u, s), L.Fork.first(q), L.Fork.base(q), h1)), f)

def left.count(+bs: C.Bls(), -s: Fl.Step, -t: Fl.Step, +k: Nat, +m: Nat, h: Left(bs, s, t, k, m)) -> Gc.Le(k, m):
  (+j, (a, _)) = h
  K.le.trans(k, Nat.add(k, j), m, K.le.add(k, j), a)

def L.lanes_end_when_one_lane_ends(Has, bs, ns, t, a, c, n, runs, ends):
  left.count(bs, P.At(bs, c, Nil{}), P.At(bs, L.Trace.call(t, c), Nil{}), L.Trace.count(t), n,
    counts(Has, bs, ns, t, a, c, Nil{}, runs, Nil{}, {==}, n, (%Equal.sym(Ss.Call, L.Call.over(c, Nil{}), c, C.over.nil(c)) : Ended(bs, Ss.Call.step(bs, _), n); ends)))
