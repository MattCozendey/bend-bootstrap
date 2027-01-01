# How many steps each job has left
# ================================
#
# For the progress of the lanes (handover/progress.txt, part Work). Work(own, p, c): the work own of a helper that is at p is over after c steps of Flow. FACT work.went: after n steps it has fewer, by lanes_went.bend. FACT news: the offers
# of a task at p have no more steps than the task itself, by left_offer.bend. A call can make new offers with no step, when it goes over into another one. So the cost of a job (Job, Costs) is three times its steps and the goes that its call
# has left (Point.passes), which are at most 2. FACT went: it falls with each step, and with each go. Nothing here looks at the machine.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/left.bend as L
import ../../../../Compiler/Native/proofs/left_beside.bend as Lb
import ../../../../Compiler/Native/proofs/left_offer.bend as Lo
import ../../../../Compiler/Native/proofs/over_run.bend as Ov
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_own.bend as Ow
import ./lanes_blank.bend as Bl
import ./lanes_table.bend as T
import ./lanes_went.bend as W

def Bs() -> Data:
  L.Bs()

def Fs() -> Data:
  L.Fs()

# The cost
# --------

def Three(+c: Nat) -> Nat:
  Nat.add(c, Nat.add(c, c))

# of a run at p that has c steps left
def Costs(+p: S.Point, +c: Nat) -> Nat:
  Nat.add(W.Point.passes(p), Three(c))

# more than each run of so many steps
def Limit(+most: Nat) -> Nat:
  2n+Three(most)

def eval.two(v: Fl.Val) -> T.Le(W.Eval.passes(v), 2n):
  match v:
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def passes.two(p: S.Point) -> T.Le(W.Point.passes(p), 2n):
  match p:
    case S.Point.waits{_, _, _, _}:
      {==}
    case S.Point.call{Ss.Call.done{_}}:
      {==}
    case S.Point.call{Ss.Call.block{_, _, _, _}}:
      {==}
    case S.Point.call{Ss.Call.eval{v, _}}:
      eval.two(v)
    case S.Point.call{Ss.Call.apply{_, _, _, _}}:
      {==}
    case S.Point.call{Ss.Call.call{_, _, _, _, _}}:
      {==}

def V3(+i: Nat) -> Li.E:
  Li.E.a{Li.E.v{i}, Li.E.a{Li.E.v{i}, Li.E.v{i}}}

def costs.step(+p: S.Point, +q: S.Point, +c: Nat, +d: Nat, +l: T.Le(1n+d, c)) -> T.Le(1n+Costs(q, d), Costs(p, c)):
  +x = W.Point.passes(p)
  +y = W.Point.passes(q)
  Li.le([x, y, c, d], [Li.Two{Li.E.v{1n}, Li.E.k{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{3n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{3n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{3n}}, Li.E.v{2n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, V3(3n)}}, Li.E.a{Li.E.v{0n}, V3(2n)}, (passes.two(q), (l, (l, (l, Unit{})))), {==})

def costs.limit(+p: S.Point, +c: Nat, +most: Nat, +l: T.Le(c, most)) -> T.Le(Costs(p, c), Limit(most)):
  B.le.add2(W.Point.passes(p), Three(c), 2n, Three(most), passes.two(p), B.le.add2(c, Nat.add(c, c), most, Nat.add(most, most), l, B.le.add2(c, c, most, most, l, l)))

# A run at p with c steps left came to q, and has d left. n steps: d is less, or n is 0 and d is c
def Down(+n: Nat, +d: Nat, +c: Nat) -> Data:
  Either<&2, &2, K.P2({n == 0n : Nat}, {d == c : Nat}), T.Le(1n+d, c)>

# with a step, or with fewer goes
def Falls(+p: S.Point, +q: S.Point, +n: Nat) -> Data:
  Either<&2, &2, T.Le(1n, n), T.Le(1n+W.Point.passes(q), W.Point.passes(p))>

def costs.falls(+p: S.Point, +q: S.Point, +n: Nat, +d: Nat, +c: Nat, m: Down(n, d, c), f: Falls(p, q, n)) -> T.Le(1n+Costs(q, d), Costs(p, c)):
  match m f:
    case Inr{l} _:
      costs.step(p, q, c, d, l)
    case Inl{Tuple{z, _}} Inl{l}:
      K.ff(T.Le(1n+Costs(q, d), Costs(p, c)), (%z : T.Le(1n, _); l))
    case Inl{Tuple{_, e}} Inr{l}:
      (%e : T.Le(1n+Costs(q, d), Costs(p, _)); B.le.add2(1n+W.Point.passes(q), Three(d), W.Point.passes(p), Three(d), l, K.le.refl(Three(d))))

def le.cases.up(+a: Nat, +b: Nat, +k: Nat, h: Either<&2, &2, {a == b : Nat}, T.Le(1n+Nat.add(a, k), Nat.add(b, k))>) -> Either<&2, &2, {1n+a == 1n+b : Nat}, T.Le(2n+Nat.add(a, k), 1n+Nat.add(b, k))>:
  match h:
    case Inl{e}:
      Inl{Equal.cong(Nat, Nat, z => 1n+z, a, b, e)}
    case Inr{l}:
      Inr{l}

def le.cases(+a: Nat, +b: Nat, +k: Nat, h: T.Le(a, b)) -> Either<&2, &2, {a == b : Nat}, T.Le(1n+Nat.add(a, k), Nat.add(b, k))>:
  match a b:
    case 0n 0n:
      Inl{{==}}
    case 0n 1n+(+b0):
      Inr{L.le.right(b0, k)}
    case 1n+(+a0) 0n:
      K.ff(Either<&2, &2, {1n+a0 == 0n : Nat}, T.Le(1n+Nat.add(1n+a0, k), Nat.add(0n, k))>, h)
    case 1n+(+a0) 1n+(+b0):
      le.cases.up(a0, b0, k, le.cases(a0, b0, k, h))

def costs.stays.of(+x: Nat, +y: Nat, +n: Nat, +c: Nat, z: {n == 0n : Nat}, h: Either<&2, &2, {y == x : Nat}, T.Le(1n+Nat.add(y, Three(c)), Nat.add(x, Three(c)))>) -> Down(n, Nat.add(y, Three(c)), Nat.add(x, Three(c))):
  match h:
    case Inl{e}:
      Inl{(z, Equal.cong(Nat, Nat, w => Nat.add(w, Three(c)), y, x, e))}
    case Inr{l}:
      Inr{l}

# no step, and no more goes
def costs.stays(+p: S.Point, +q: S.Point, +n: Nat, +d: Nat, +c: Nat, +z: {n == 0n : Nat}, l: T.Le(W.Point.passes(q), W.Point.passes(p)), m: Down(n, d, c)) -> Down(n, Costs(q, d), Costs(p, c)):
  match m:
    case Inr{k}:
      Inr{costs.step(p, q, c, d, k)}
    case Inl{Tuple{_, e}}:
      (%e : Down(n, Costs(q, d), Costs(p, _)); costs.stays.of(W.Point.passes(p), W.Point.passes(q), n, d, z, le.cases(W.Point.passes(q), W.Point.passes(p), Three(d), l)))

# A call beside
# -------------

# b ends after c steps, on the frames fs
def Runs(+bs: Bs(), +b: Nc.Beside, +fs: Fs(), +c: Nat) -> Data:
  K.P2(L.Starts(bs, Nc.Beside.frames(b, fs)), L.Left(bs, Nc.Beside.frames(b, fs), Wa.Start(b, fs), c))

def runs.on(+bs: Bs(), b: Nc.Beside, +fs: Fs(), +fs2: Fs(), +c: Nat, +q: Cc.Free(b), h: Runs(bs, b, fs, c)) -> Runs(bs, b, fs2, c):
  match b:
    case Nc.Beside{+d, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js}:
      (+st, +l) = h
      (st, Lb.other(c, bs, d, e, hs, q, e, e, A.same.refl(hs, e), A.same.refl(hs, e), Fl.Frame{g, vs}, L.On(js, fs), Fl.Frame{g, vs}, L.On(js, fs2), st, l))

# the work for the offer o from the enter of its frame on: a step to come to b
def Offer.ends(+bs: Bs(), +o: S.Offer, +w: Nat) -> Data:
  K.P2(Cc.Free(S.Offer.beside(o)), Sigma<&2, &2, Nat, c => K.P2({w == 1n+c : Nat}, Runs(bs, S.Offer.beside(o), Nil{}, c))>)

# A blank offer has no work: whoever takes it stays at the enter of the frame till it gives the offer up
def Offer.steps(+bs: Bs(), +o: S.Offer, +w: Nat) -> Data:
  Either<&2, &2, S.Offer.blank(bs, o), Offer.ends(bs, o, w)>

# and its cost. At the enter of a frame no go is left
def Offer.costs(+bs: Bs(), +o: S.Offer, +w: Nat) -> Data:
  Sigma<&2, &2, Nat, c => K.P2({w == Three(c) : Nat}, Offer.steps(bs, o, c))>

# A job
# -----

def Work(+bs: Bs(), own: Maybe<&2, S.Own>, +p: S.Point, +c: Nat) -> Data:
  match own:
    case None{}:
      {False{} == True{} : Bool}
    case Some{S.Own{+id, +o, +fs}}:
      Either<&2, &2, K.P2({p == S.Point.call{S.Offer.enter(o, fs)} : S.Point}, Offer.steps(bs, o, c)),
        K.P2(W.Point.begun(Some{S.Own{id, o, fs}}, p), K.P2(L.Starts(bs, Nc.Beside.frames(S.Offer.beside(o), fs)), L.Left(bs, Nc.Beside.frames(S.Offer.beside(o), fs), S.Point.step(bs, p), c)))>

def work.new(+bs: Bs(), +id: Nat, +o: S.Offer, +fs: Fs(), +c: Nat, h: Offer.steps(bs, o, c)) -> Work(bs, Some{S.Own{id, o, fs}}, S.Point.call{S.Offer.enter(o, fs)}, c):
  Inl{({==}, h)}

def Job(+bs: Bs(), +own: Maybe<&2, S.Own>, +p: S.Point, +w: Nat) -> Data:
  Sigma<&2, &2, Nat, c => K.P2({w == Costs(p, c) : Nat}, Work(bs, own, p, c))>

def enter.passes(o: S.Offer, +fs: Fs()) -> {W.Point.passes(S.Point.call{S.Offer.enter(o, fs)}) == 0n : Nat}:
  match o:
    case S.Offer{Fl.Frame{_, _}, _}:
      {==}

# FACT: a new job costs what its offer costs
def job.new(+bs: Bs(), +id: Nat, +o: S.Offer, +fs: Fs(), +w: Nat, h: Offer.costs(bs, o, w)) -> Job(bs, Some{S.Own{id, o, fs}}, S.Point.call{S.Offer.enter(o, fs)}, w):
  (+c, (e, x)) = h
  (c, ((%Equal.sym(Nat, W.Point.passes(S.Point.call{S.Offer.enter(o, fs)}), 0n, enter.passes(o, fs)) : {w == Nat.add(_, Three(c)) : Nat}; e), work.new(bs, id, o, fs, c, x)))

# after n steps: moved says whether n is more than 0
def Nexts(+bs: Bs(), +own: Maybe<&2, S.Own>, +q: S.Point, +n: Nat, +c: Nat) -> Data:
  Sigma<&2, &2, Nat, d => K.P2(Down(n, d, c), Work(bs, own, q, d))>

def above.stays(n: Nat, s: Fl.Step, +bs: Bs(), +gs: Fs(), h: Ss.Above(n, bs, s, gs)) -> L.Stays(bs, gs, s, 1n+n):
  match n s:
    case 0n Fl.Step.next{Fl.State{+c, +e, +js}}:
      (h, Unit{})
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      (u, k) = h
      (u, above.stays(m, Fl.State.step(bs, Fl.State{c, e, js}), bs, gs, k))
    case 0n Fl.Step.done{+v}:
      Empty.absurd(L.Stays(bs, gs, Fl.Step.done{v}, 1n), h)
    case 0n Fl.Step.stuck{}:
      Empty.absurd(L.Stays(bs, gs, Fl.Step.stuck{}, 1n), h)
    case 0n Fl.Step.wrong{}:
      Empty.absurd(L.Stays(bs, gs, Fl.Step.wrong{}, 1n), h)
    case 1n+(+m) Fl.Step.done{+v}:
      Empty.absurd(L.Stays(bs, gs, Fl.Step.done{v}, 2n+m), h)
    case 1n+(+m) Fl.Step.stuck{}:
      Empty.absurd(L.Stays(bs, gs, Fl.Step.stuck{}, 2n+m), h)
    case 1n+(+m) Fl.Step.wrong{}:
      Empty.absurd(L.Stays(bs, gs, Fl.Step.wrong{}, 2n+m), h)

# also for no step: then nothing is asked
def stays.of(n: Nat, +s: Fl.Step, +bs: Bs(), +gs: Fs(), h: Ss.Above(Nat.sub(n, 1n), bs, s, gs)) -> L.Stays(bs, gs, s, n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+m):
      above.stays(m, s, bs, gs, (%K.sub.zero(m) : Ss.Above(_, bs, s, gs); h))

# The enter of the frame is no state above the call beside
# --------------------------------------------------------

def up.first(k: Nat, -G: Type, +bs: Bs(), +c: Fl.Code, +e: Fl.Val, +fs: Fs(), +gs: Fs(), +l: L.Le(1n+L.Len(fs), L.Len(gs)), h: Ss.Above(k, bs, Fl.Step.next{Fl.State{c, e, fs}}, gs)) -> G:
  match k:
    case 0n:
      (+js, x) = h
      L.long.no(G, js, gs, fs, x, l)
    case 1n+_:
      ((+js, x), _) = h
      L.long.no(G, js, gs, fs, x, l)

def wrong.no(k: Nat, -G: Type, +bs: Bs(), +gs: Fs(), h: Ss.Above(k, bs, Fl.Step.wrong{}, gs)) -> G:
  match k:
    case 0n:
      Empty.absurd(G, h)
    case 1n+_:
      Empty.absurd(G, h)

def start.no(ok: Bool, +k: Nat, -G: Type, +bs: Bs(), +c: Fl.Code, +e: Fl.Val, +fs: Fs(), +gs: Fs(), +l: L.Le(1n+L.Len(fs), L.Len(gs)), h: Ss.Above(k, bs, Fl.Step.start(ok, c, e, fs), gs)) -> G:
  match ok:
    case True{}:
      up.first(k, G, bs, c, e, fs, gs, l, h)
    case False{}:
      wrong.no(k, G, bs, gs, h)

def enter.no(b: Maybe<&2, Fl.Block>, +k: Nat, -G: Type, +bs: Bs(), +e: Fl.Val, +fs: Fs(), +gs: Fs(), +l: L.Le(1n+L.Len(fs), L.Len(gs)), h: Ss.Above(k, bs, Fl.Step.enter(b, Fl.Way.frame{}, e, fs), gs)) -> G:
  match b:
    case Some{Fl.Block{+f, +w, +n, +c}}:
      start.no(Bool.and(Fl.Way.is_eq(w, Fl.Way.frame{}), Nat.is_eq(n, Fl.Val.length(e))), k, G, bs, c, e, fs, gs, l, h)
    case None{}:
      wrong.no(k, G, bs, gs, h)

def new.above(o: S.Offer, +k: Nat, -G: Type, +bs: Bs(), +fs: Fs(), h: Ss.Above(k, bs, S.Point.step(bs, S.Point.call{S.Offer.enter(o, fs)}), Nc.Beside.frames(S.Offer.beside(o), fs))) -> G:
  match o:
    case S.Offer{Fl.Frame{+f, +vs}, Nc.Beside{+c, +e, +hs, +g, +gs, +js}}:
      enter.no(Fl.Block.find(bs, f), k, G, bs, Fl.Val.con{Fl.Val.opq{}, vs}, fs, Con{g, L.On(js, fs)}, Lo.on.len(js, fs), h)

def new.begun(+o: S.Offer, -G: Type, +id: Nat, +fs: Fs(), +p: S.Point, h: W.Point.begun(Some{S.Own{id, o, fs}}, p), e: {p == S.Point.call{S.Offer.enter(o, fs)} : S.Point}) -> G:
  K.ft(G, (%Ow.enters(id, o, fs) : {_ == False{} : Bool}; (%e : W.Point.begun(Some{S.Own{id, o, fs}}, _); h)))

# Some steps
# ----------

# n is 0, or the work has begun now
def Now(+own: Maybe<&2, S.Own>, +q: S.Point, +n: Nat) -> Data:
  Either<&2, &2, {n == 0n : Nat}, K.P2(T.Le(1n, n), W.Point.begun(own, q))>

def now.begun(+own: Maybe<&2, S.Own>, +q: S.Point, +n: Nat, +l: T.Le(1n, n), h: Now(own, q, n)) -> W.Point.begun(own, q):
  match h:
    case Inl{e}:
      K.ff(W.Point.begun(own, q), (%e : T.Le(1n, _); l))
    case Inr{x}:
      (_, b) = x
      b

def less.of(n: Nat, +i: Nat, +c: Nat, l: T.Le(1n, n), e: {c == Nat.add(n, i) : Nat}) -> T.Le(1n+i, c):
  match n:
    case 0n:
      K.ff(T.Le(1n+i, c), l)
    case 1n+(+m):
      %Equal.sym(Nat, c, 1n+Nat.add(m, i), e) : T.Le(1n+i, _)
      L.le.right(m, i)

# from b on
def went.on(+bs: Bs(), +id: Nat, +o: S.Offer, +fs: Fs(), +s: Fl.Step, +q: S.Point, +n: Nat, +m: Nat, +c: Nat, +c0: Nat, +st: L.Starts(bs, Nc.Beside.frames(S.Offer.beside(o), fs)), bg: W.Point.begun(Some{S.Own{id, o, fs}}, q),
  r: {Fl.State.run(m, bs, s) == S.Point.step(bs, q) : Fl.Step}, le: @+i: Nat -> {c0 == Nat.add(m, i) : Nat} -> T.Le(1n+i, c), mv: L.Moved(bs, Nc.Beside.frames(S.Offer.beside(o), fs), s, m, c0)) -> Nexts(bs, Some{S.Own{id, o, fs}}, q, n, c):
  (+i, (e, l)) = mv
  (i, (Inr{le(i)(e)}, Inr{(bg, (st, (%r : L.Left(bs, Nc.Beside.frames(S.Offer.beside(o), fs), _, i); l)))}))

def went.later(+bs: Bs(), +id: Nat, +o: S.Offer, +fs: Fs(), +p: S.Point, +q: S.Point, +n: Nat, +c: Nat, j: Work(bs, Some{S.Own{id, o, fs}}, p, c), nw: Now(Some{S.Own{id, o, fs}}, q, n), +l: T.Le(1n, n), r: {Fl.State.run(n, bs, S.Point.step(bs, p)) == S.Point.step(bs, q) : Fl.Step},
  h: Ss.Above(Nat.sub(n, 1n), bs, S.Point.step(bs, p), Nc.Beside.frames(S.Offer.beside(o), fs))) -> Nexts(bs, Some{S.Own{id, o, fs}}, q, n, c):
  match j:
    case Inl{x}:
      (e, _) = x
      new.above(o, Nat.sub(n, 1n), Nexts(bs, Some{S.Own{id, o, fs}}, q, n, c), bs, fs, (%e : Ss.Above(Nat.sub(n, 1n), bs, S.Point.step(bs, _), Nc.Beside.frames(S.Offer.beside(o), fs)); h))
    case Inr{x}:
      (_, (+st, le)) = x
      went.on(bs, id, o, fs, S.Point.step(bs, p), q, n, n, c, c, st, now.begun(Some{S.Own{id, o, fs}}, q, n, l, nw), r, +i => e => less.of(n, i, c, l, e),
        L.move(n, c, S.Point.step(bs, p), bs, Nc.Beside.frames(S.Offer.beside(o), fs), st, le, stays.of(n, S.Point.step(bs, p), bs, Nc.Beside.frames(S.Offer.beside(o), fs), h)))

def one.more(+m: Nat, +i: Nat, +c0: Nat, +c: Nat, ec: {c == 1n+c0 : Nat}, e: {c0 == Nat.add(m, i) : Nat}) -> T.Le(1n+i, c):
  less.of(1n+m, i, c, K.le.of_zero(m), Equal.trans(Nat, c, 1n+c0, 1n+Nat.add(m, i), ec, Equal.cong(Nat, Nat, z => 1n+z, c0, Nat.add(m, i), e)))

def went.from(+bs: Bs(), +id: Nat, +o: S.Offer, +fs: Fs(), +s: Fl.Step, +q: S.Point, +n: Nat, +m: Nat, +c: Nat, +c0: Nat, h: K.P2(L.Starts(bs, Nc.Beside.frames(S.Offer.beside(o), fs)), L.Left(bs, Nc.Beside.frames(S.Offer.beside(o), fs), s, c0)), bg: W.Point.begun(Some{S.Own{id, o, fs}}, q),
  r: {Fl.State.run(m, bs, s) == S.Point.step(bs, q) : Fl.Step}, le: @+i: Nat -> {c0 == Nat.add(m, i) : Nat} -> T.Le(1n+i, c), u: L.Stays(bs, Nc.Beside.frames(S.Offer.beside(o), fs), s, m)) -> Nexts(bs, Some{S.Own{id, o, fs}}, q, n, c):
  (+st, l) = h
  went.on(bs, id, o, fs, s, q, n, m, c, c0, st, bg, r, le, L.move(m, c0, s, bs, Nc.Beside.frames(S.Offer.beside(o), fs), st, l, u))

def went.first(+bs: Bs(), +id: Nat, +o: S.Offer, +fs: Fs(), +p: S.Point, +q: S.Point, +n: Nat, +m: Nat, +c: Nat, +cm: S.Offer.comes(bs, o), j: Work(bs, Some{S.Own{id, o, fs}}, p, c), nw: Now(Some{S.Own{id, o, fs}}, q, n), pe: {p == S.Point.call{S.Offer.enter(o, fs)} : S.Point}, en: {n == 1n+m : Nat},
  r: {Fl.State.run(m, bs, S.Beside.go(S.Offer.beside(o), fs)) == S.Point.step(bs, q) : Fl.Step}, h: Ss.Above(Nat.sub(m, 1n), bs, S.Beside.go(S.Offer.beside(o), fs), Nc.Beside.frames(S.Offer.beside(o), fs))) -> Nexts(bs, Some{S.Own{id, o, fs}}, q, n, c):
  match j:
    case Inl{Tuple{_, Inl{+z}}}:
      Empty.absurd(Nexts(bs, Some{S.Own{id, o, fs}}, q, n, c), Bl.never(bs, o, z, cm))
    case Inl{Tuple{_, Inr{Tuple{+fr, Tuple{+c0, Tuple{+ec, ru}}}}}}:
      went.from(bs, id, o, fs, S.Beside.go(S.Offer.beside(o), fs), q, n, m, c, c0, runs.on(bs, S.Offer.beside(o), Nil{}, fs, c0, fr, ru), now.begun(Some{S.Own{id, o, fs}}, q, n, (%Equal.sym(Nat, n, 1n+m, en) : T.Le(1n, _); K.le.of_zero(m)), nw), r, +i => e => one.more(m, i, c0, c, ec, e),
        stays.of(m, S.Beside.go(S.Offer.beside(o), fs), bs, Nc.Beside.frames(S.Offer.beside(o), fs), h))
    case Inr{x}:
      (b, _) = x
      new.begun(o, Nexts(bs, Some{S.Own{id, o, fs}}, q, n, c), id, fs, p, b, pe)

# a call that goes over into another one costs the same
def went.over(+bs: Bs(), +id: Nat, +o: S.Offer, +fs: Fs(), +p: S.Point, +q: S.Point, +c: Nat, a: W.Point.begun(Some{S.Own{id, o, fs}}, p), b: W.Point.begun(Some{S.Own{id, o, fs}}, q), g: {S.Point.step(bs, p) == S.Point.step(bs, q) : Fl.Step}, j: Work(bs, Some{S.Own{id, o, fs}}, p, c)) ->
  Work(bs, Some{S.Own{id, o, fs}}, q, c):
  match j:
    case Inl{Tuple{e, _}}:
      new.begun(o, Work(bs, Some{S.Own{id, o, fs}}, q, c), id, fs, p, a, e)
    case Inr{Tuple{_, Tuple{st, l}}}:
      Inr{(b, (st, (%g : L.Left(bs, Nc.Beside.frames(S.Offer.beside(o), fs), _, c); l)))}

# FACT
def work.went(+bs: Bs(), own: Maybe<&2, S.Own>, +p: S.Point, +q: S.Point, +n: Nat, +c: Nat, j: Work(bs, own, p, c), nw: Now(own, q, n), h: W.Point.went(own, bs, p, q, n)) -> Nexts(bs, own, q, n, c):
  match own h:
    case None{} _:
      K.ff(Nexts(bs, None{}, q, n, c), j)
    case Some{S.Own{+id, +o, +fs}} Inl{Tuple{e, Inl{g}}}:
      (c, (Inl{(e, {==})}, (%g : Work(bs, Some{S.Own{id, o, fs}}, _, c); j)))
    case Some{S.Own{+id, +o, +fs}} Inl{Tuple{e, Inr{Tuple{Tuple{a, b}, g}}}}:
      (c, (Inl{(e, {==})}, went.over(bs, id, o, fs, p, q, c, a, b, g, j)))
    case Some{S.Own{+id, +o, +fs}} Inr{Inl{x}}:
      (l, (r, a)) = x
      went.later(bs, id, o, fs, p, q, n, c, j, nw, l, r, a)
    case Some{S.Own{+id, +o, +fs}} Inr{Inr{x}}:
      ((cm, pe), (+m, (en, (r, a)))) = x
      went.first(bs, id, o, fs, p, q, n, m, c, cm, j, nw, pe, en, r, a)

# the cost of a job after n steps
def Next(+bs: Bs(), +own: Maybe<&2, S.Own>, +q: S.Point, +n: Nat, +w: Nat) -> Data:
  Sigma<&2, &2, Nat, v => K.P2(Down(n, v, w), Job(bs, own, q, v))>

def Less(+bs: Bs(), +own: Maybe<&2, S.Own>, +q: S.Point, +w: Nat) -> Data:
  Sigma<&2, &2, Nat, v => K.P2(T.Le(1n+v, w), Job(bs, own, q, v))>

def less.to(+bs: Bs(), +own: Maybe<&2, S.Own>, +p: S.Point, +q: S.Point, +n: Nat, +c: Nat, +w: Nat, e: {w == Costs(p, c) : Nat}, f: Falls(p, q, n), h: Nexts(bs, own, q, n, c)) -> Less(bs, own, q, w):
  (+d, (m, j)) = h
  (Costs(q, d), ((%Equal.sym(Nat, w, Costs(p, c), e) : T.Le(1n+Costs(q, d), _); costs.falls(p, q, n, d, c, m, f)), (d, ({==}, j))))

def next.to(+bs: Bs(), +own: Maybe<&2, S.Own>, +p: S.Point, +q: S.Point, +n: Nat, +c: Nat, +w: Nat, e: {w == Costs(p, c) : Nat}, z: {n == 0n : Nat}, l: T.Le(W.Point.passes(q), W.Point.passes(p)), h: Nexts(bs, own, q, n, c)) -> Next(bs, own, q, n, w):
  (+d, (m, j)) = h
  (Costs(q, d), ((%Equal.sym(Nat, w, Costs(p, c), e) : Down(n, Costs(q, d), _); costs.stays(p, q, n, d, c, z, l, m)), (d, ({==}, j))))

# FACT: a job that did a step, or has fewer goes, costs less
def went.falls(+bs: Bs(), +own: Maybe<&2, S.Own>, +p: S.Point, +q: S.Point, +n: Nat, +w: Nat, j: Job(bs, own, p, w), nw: Now(own, q, n), h: W.Point.went(own, bs, p, q, n), f: Falls(p, q, n)) -> Less(bs, own, q, w):
  (+c, (e, x)) = j
  less.to(bs, own, p, q, n, c, w, e, f, work.went(bs, own, p, q, n, c, x, nw, h))

# FACT: with no step, and no more goes, it costs no more
def went.stays(+bs: Bs(), +own: Maybe<&2, S.Own>, +p: S.Point, +q: S.Point, +n: Nat, +w: Nat, j: Job(bs, own, p, w), h: W.Point.went(own, bs, p, q, n), +z: {n == 0n : Nat}, l: T.Le(W.Point.passes(q), W.Point.passes(p))) -> Next(bs, own, q, n, w):
  (+c, (e, x)) = j
  next.to(bs, own, p, q, n, c, w, e, z, l, work.went(bs, own, p, q, n, c, x, Inl{z}, h))

# The offers of a task
# --------------------

# the step of a call gives a value to the frames that the call has, or goes on above them
def Stands(+bs: Bs(), +s: Fl.Step, +fs: Fs()) -> Data:
  Sigma<&2, &2, Fl.Step, z => {s == Ov.Over(bs, z, fs) : Fl.Step}>

def stands.enter(+bs: Bs(), +b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: Fs()) -> Stands(bs, Fl.Step.enter(b, w, vs, fs), fs):
  (Fl.Step.enter(b, w, vs, Nil{}), Ov.enter(b, bs, fs, w, vs, Nil{}))

def block.frame(vs: Fl.Val, +bs: Bs(), +f: Nt.Fn, +fs: Fs()) -> Stands(bs, Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.frame{}, vs, fs), S.Call.frames(Ss.Call.block{f, Fl.Way.frame{}, vs, fs})):
  match vs:
    case Fl.Val.con{+v, +r}:
      (Fl.Step.done{v}, {==})
    case Fl.Val.lab{+x0}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.lab{x0}, fs)
    case Fl.Val.rfl{}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.rfl{}, fs)
    case Fl.Val.opq{}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.opq{}, fs)
    case Fl.Val.tup{+x0, +x1, +x2}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.tup{x0, x1, x2}, fs)
    case Fl.Val.ctor{+x0, +x1}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.ctor{x0, x1}, fs)
    case Fl.Val.nat{+x0}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.nat{x0}, fs)
    case Fl.Val.u32{+x0}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.u32{x0}, fs)
    case Fl.Val.word{+x0, +x1}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.word{x0, x1}, fs)
    case Fl.Val.odd{+x0}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.odd{x0}, fs)
    case Fl.Val.fun{+x0, +x1}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.fun{x0, x1}, fs)
    case Fl.Val.exp{+x0, +x1}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.exp{x0, x1}, fs)
    case Fl.Val.nil{}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.nil{}, fs)

def call.stands(c: Ss.Call, +bs: Bs()) -> Stands(bs, Ss.Call.step(bs, c), S.Call.frames(c)):
  match c:
    case Ss.Call.done{+v}:
      (Fl.Step.done{v}, {==})
    case Ss.Call.block{+f, Fl.Way.frame{}, +vs, +fs}:
      block.frame(vs, bs, f, fs)
    case Ss.Call.block{+f, Fl.Way.fun{+d}, +vs, +fs}:
      (Fl.Step.app.enter(Fl.Block.find(bs, f), d, vs, Nil{}), Ov.app.enter(Fl.Block.find(bs, f), bs, fs, d, vs, Nil{}))
    case Ss.Call.block{+f, Fl.Way.run{}, +vs, +fs}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs)
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, +fs}:
      stands.enter(bs, Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs)
    case Ss.Call.eval{+v, +fs}:
      (Fl.Step.eval(bs, v, Nil{}), Ov.eval(Fl.Val.is_data(v), bs, fs, v, Nil{}))
    case Ss.Call.apply{+t, +f, +p, +fs}:
      (Fl.Step.apply(bs, t, f, p, Nil{}), Ov.apply(bs, fs, t, f, p, Nil{}))
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      (Fl.Step.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, Nil{}), Ov.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, fs, f, x, Nil{}))

def point.stands(p: S.Point, +bs: Bs()) -> Stands(bs, S.Point.step(bs, p), S.Point.stay(p)):
  match p:
    case S.Point.call{+c}:
      call.stands(c, bs)
    case S.Point.waits{+id, +o, Nc.Beside{+c, +e, +hs, +g, +gs, +js}, +fs}:
      (Fl.Step.next{Fl.State{c, e, Con{g, js}}}, {==})

# an offer that costs k at most
def Cheap(+bs: Bs(), +o: S.Offer, +k: Nat) -> Data:
  Sigma<&2, &2, Nat, w => K.P2(T.Le(w, k), Offer.costs(bs, o, w))>

def three.le(+a: Nat, +b: Nat, +l: T.Le(a, b)) -> T.Le(Three(a), Three(b)):
  B.le.add2(a, Nat.add(a, a), b, Nat.add(b, b), l, B.le.add2(a, a, b, b, l, l))

def cheap.of(+bs: Bs(), +f: Fl.Frame, +b: Nc.Beside, +k: Nat, +q: Cc.Free(b), h: Lo.Costs(bs, b, Nil{}, k)) -> Cheap(bs, S.Offer{f, b}, Three(k)):
  (+c, (l, (st, le))) = h
  (Three(1n+c), (three.le(1n+c, k, l), (1n+c, ({==}, Inr{(q, (c, ({==}, (st, le))))}))))

def offer.at(+bs: Bs(), f: Fl.Frame, +b: Nc.Beside, +k0: Nat, +k: Nat, +gs: Fs(), +s: Fl.Step, +js: Fs(), +us: Fs(), +o: L.Starts(bs, gs), +found: {Nc.Frame.beside(k0, bs, [0n], f, Fl.Val.opq{}) == Some{b} : Maybe<&2, Nc.Beside>}, z: Stands(bs, s, L.On(js, Con{f, L.On(us, gs)})),
  h: L.Left(bs, gs, s, k)) -> Cheap(bs, S.Offer{f, b}, Three(k)):
  match f:
    case Fl.Frame{+f0, +vs}:
      (+t, +e) = z
      cheap.of(bs, Fl.Frame{f0, vs}, b, k, Cc.find.free(k0, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f0, vs}, Nil{}}), [0n], b, found),
        Lo.cost.over(t, js, k0, k, bs, gs, us, o, b, f0, vs, Nil{}, found, (%e : L.Left(bs, gs, _, k); h)))

def offer.new(+bs: Bs(), +f: Fl.Frame, +b: Nc.Beside, +k: Nat, +gs: Fs(), +p: S.Point, +fs: Fs(), +o: L.Starts(bs, gs), +h: L.Left(bs, gs, S.Point.step(bs, p), k), found: Hp.Ex(Nat, k0 => {Nc.Frame.beside(k0, bs, [0n], f, Fl.Val.opq{}) == Some{b} : Maybe<&2, Nc.Beside>}),
  st: Hp.Ex(Fs(), us => {S.Point.stay(p) == L.On(us, Con{f, fs}) : Fs()}), lo: Hp.Ex(Fs(), us => {fs == L.On(us, gs) : Fs()})) -> Cheap(bs, S.Offer{f, b}, Three(k)):
  (+k0, +g) = found
  (+js, +e) = st
  (+us, +x) = lo
  offer.at(bs, f, b, k0, k, gs, S.Point.step(bs, p), js, us, o, g, (%x : Stands(bs, S.Point.step(bs, p), L.On(js, Con{f, _})); (%e : Stands(bs, S.Point.step(bs, p), _); point.stands(p, bs))), h)

def cheap.blank(+bs: Bs(), +o: S.Offer, +k: Nat, +z: S.Offer.blank(bs, o)) -> Cheap(bs, o, k):
  (0n, (K.le.of_zero(k), (0n, ({==}, Inl{z}))))

def offer.any(+bs: Bs(), +f: Fl.Frame, +b: Nc.Beside, +k: Nat, +gs: Fs(), +p: S.Point, +fs: Fs(), +o: L.Starts(bs, gs), +h: L.Left(bs, gs, S.Point.step(bs, p), k), found: S.Offer.fine(bs, S.Offer{f, b}),
  st: Hp.Ex(Fs(), us => {S.Point.stay(p) == L.On(us, Con{f, fs}) : Fs()}), lo: Hp.Ex(Fs(), us => {fs == L.On(us, gs) : Fs()})) -> Cheap(bs, S.Offer{f, b}, Three(k)):
  match found:
    case Inl{x}:
      offer.new(bs, f, b, k, gs, p, fs, o, h, x, st, lo)
    case Inr{+z}:
      cheap.blank(bs, S.Offer{f, b}, Three(k), z)

# Rows for all open offers of es: each has steps enough in the table t
def Named.in(xs: W.Names(), +bs: Bs(), +t: T.Rows()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{S.Named{+id, +o}, rest}:
      K.P2(Sigma<&2, &2, Nat, c => K.P2(T.In(t, T.Row{id, c}), Offer.costs(bs, o, c))>, Named.in(rest, bs, t))

def named.more(xs: W.Names(), +bs: Bs(), +t: T.Rows(), +y: T.Row, h: Named.in(xs, bs, t)) -> Named.in(xs, bs, Con{y, t}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{S.Named{+id, +o}, +rest}:
      ((+c, (i, q)), r) = h
      ((c, (Inr{i}, q)), named.more(rest, bs, t, y, r))

def News(+xs: W.Names(), +bs: Bs(), +n: Nat, +k: Nat) -> Data:
  Sigma<&2, &2, T.Rows(), ls => K.P2(T.Few(ls, n, k), Named.in(xs, bs, ls))>

def few.more(ls: T.Rows(), n: Nat, +k: Nat, h: T.Few(ls, n, k)) -> T.Few(ls, 1n+n, k):
  match ls n:
    case Nil{} _:
      Unit{}
    case Con{T.Row{+i, +c}, +r} 1n+(+m):
      (a, b) = h
      (a, few.more(r, m, k, b))
    case Con{T.Row{+i, +c}, +r} 0n:
      K.ff(T.Few(Con{T.Row{i, c}, r}, 1n, k), h)

def news.skip(+xs: W.Names(), +bs: Bs(), +n: Nat, +k: Nat, h: News(xs, bs, n, k)) -> News(xs, bs, 1n+n, k):
  (+ls, (f, i)) = h
  (ls, (few.more(ls, n, k, f), i))

def news.con(+xs: W.Names(), +bs: Bs(), +n: Nat, +k: Nat, +id: Nat, +o: S.Offer, c: Cheap(bs, o, k), h: News(xs, bs, n, k)) -> News(Con{S.Named{id, o}, xs}, bs, 1n+n, k):
  (+w, (l, q)) = c
  (+ls, (f, i)) = h
  (Con{T.Row{id, w}, ls}, ((l, f), ((w, (Inl{{==}}, q)), named.more(xs, bs, ls, T.Row{id, w}, i))))

def news.if(taken: Bool, +xs: W.Names(), +bs: Bs(), +n: Nat, +k: Nat, +id: Nat, +o: S.Offer, c: Cheap(bs, o, k), h: News(xs, bs, n, k)) -> News(Bool.pick(W.Names(), taken, xs, Con{S.Named{id, o}, xs}), bs, 1n+n, k):
  match taken:
    case True{}:
      news.skip(xs, bs, n, k, h)
    case False{}:
      news.con(xs, bs, n, k, id, o, c, h)

def few.up(ls: T.Rows(), n: Nat, +j: Nat, +k: Nat, +l: T.Le(j, k), h: T.Few(ls, n, j)) -> T.Few(ls, n, k):
  match ls n:
    case Nil{} _:
      Unit{}
    case Con{T.Row{+i, +c}, +r} 1n+(+m):
      (a, b) = h
      (K.le.trans(c, j, k, a, l), few.up(r, m, j, k, l, b))
    case Con{T.Row{+i, +c}, +r} 0n:
      K.ff(T.Few(Con{T.Row{i, c}, r}, 0n, k), h)

# the offers of a run at p that has c steps left cost no more than the run
def news.up(+xs: W.Names(), +bs: Bs(), +n: Nat, +p: S.Point, +c: Nat, h: News(xs, bs, n, Three(c))) -> News(xs, bs, n, Costs(p, c)):
  (+ls, (f, i)) = h
  (ls, (few.up(ls, n, Three(c), Costs(p, c), L.le.right(W.Point.passes(p), Three(c)), f), i))

# FACT
def news(es: List<&2, S.Entry>, n: Nat, +bs: Bs(), +had: W.Nats(), +gs: Fs(), +p: S.Point, +k: Nat, +o: L.Starts(bs, gs), +h: L.Left(bs, gs, S.Point.step(bs, p), k), l: T.Le(List.length(&2, S.Entry, es), n), op: W.Entries.open(es, bs, p, gs)) ->
  News(W.Entries.free(es, had), bs, n, Three(k)):
  match es n:
    case Nil{} _:
      (Nil{}, (Unit{}, Unit{}))
    case Con{S.Entry{+id, S.Offer{+f, +b}, S.Phase.open{}, +fs}, +rest} 1n+(+m):
      ((a, (s, u)), r) = op
      news.if(S.Nats.has(had, id), W.Entries.free(rest, had), bs, m, Three(k), id, S.Offer{f, b}, offer.any(bs, f, b, k, gs, p, fs, o, h, a, s, u), news(rest, m, bs, had, gs, p, k, o, h, l, r))
    case Con{S.Entry{+id, +x, S.Phase.given{}, +fs}, +rest} 1n+(+m):
      news.skip(W.Entries.free(rest, had), bs, m, Three(k), news(rest, m, bs, had, gs, p, k, o, h, l, op))
    case Con{S.Entry{+id, +x, S.Phase.self{+r}, +fs}, +rest} 1n+(+m):
      news.skip(W.Entries.free(rest, had), bs, m, Three(k), news(rest, m, bs, had, gs, p, k, o, h, l, op))
    case Con{S.Entry.closed{+f, +fs}, +rest} 1n+(+m):
      news.skip(W.Entries.free(rest, had), bs, m, Three(k), news(rest, m, bs, had, gs, p, k, o, h, l, op))
    case Con{+x, +rest} 0n:
      K.ff(News(W.Entries.free(Con{x, rest}, had), bs, 0n, Three(k)), l)
