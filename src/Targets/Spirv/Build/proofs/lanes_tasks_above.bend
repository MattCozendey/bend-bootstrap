# What a task of the lanes does: a way above some frames, and the frames of a call
# ================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_ways.bend as W

# Frames on frames
# ----------------

def on.over(+gs: P.Fs(), +fs: P.Fs(), o: T.On(gs, fs)) -> P.Over(gs, fs):
  (+js, q) = o
  (js, q)

def over.on(+gs: P.Fs(), +fs: P.Fs(), o: P.Over(gs, fs)) -> T.On(gs, fs):
  (+js, q) = o
  (js, q)

def on.refl(+fs: P.Fs()) -> T.On(fs, fs):
  (Nil{}, {==})

def on.trans(+gs: P.Fs(), +hs: P.Fs(), +fs: P.Fs(), a: T.On(gs, hs), b: T.On(hs, fs)) -> T.On(gs, fs):
  (+js, +q) = b
  over.on(gs, fs, P.over.down(gs, hs, js, fs, q, on.over(gs, hs, a)))

def on.con(+f: Fl.Frame, +fs: P.Fs()) -> T.On(Con{f, fs}, fs):
  ([f], {==})

# Runs
# ----

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# as Ss.Above, when the step after the last one is over fs too
def above.last(n: Nat, +bs: P.Bls(), s: Fl.Step, +u: Fl.Step, +fs: P.Fs(), a: Ss.Above(n, bs, s, fs), q: {Fl.State.run(1n+n, bs, s) == u : Fl.Step}, z: Ss.Above(0n, bs, u, fs)) -> Ss.Above(1n+n, bs, s, fs):
  match n s:
    case 0n Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (a, (%Equal.trans(Fl.Step, u, Fl.State.run(0n, bs, Fl.State.step(bs, Fl.State{c, e, gs})), Fl.State.step(bs, Fl.State{c, e, gs}), Equal.sym(Fl.Step, Fl.State.run(0n, bs, Fl.State.step(bs, Fl.State{c, e, gs})), u, q), C.run.zero(bs, Fl.State.step(bs, Fl.State{c, e, gs}))) : Ss.Above(0n, bs, _, fs); z))
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (o, rest) = a
      (o, above.last(m, bs, Fl.State.step(bs, Fl.State{c, e, gs}), u, fs, rest, q, z))
    case 0n Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(1n, bs, Fl.Step.done{v}, fs), a)
    case 0n Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(1n, bs, Fl.Step.stuck{}, fs), a)
    case 0n Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(1n, bs, Fl.Step.wrong{}, fs), a)
    case 1n+(+m) Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(2n+m, bs, Fl.Step.done{v}, fs), a)
    case 1n+(+m) Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(2n+m, bs, Fl.Step.stuck{}, fs), a)
    case 1n+(+m) Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(2n+m, bs, Fl.Step.wrong{}, fs), a)

def above.full(n: Nat, +bs: P.Bls(), +s: Fl.Step, +u: Fl.Step, +fs: P.Fs(), a: Ss.Above(Nat.sub(n, 1n), bs, s, fs), q: {Fl.State.run(n, bs, s) == u : Fl.Step}, z: Ss.Above(0n, bs, u, fs)) -> Ss.Above(n, bs, s, fs):
  match n:
    case 0n:
      a
    case 1n+(+m):
      above.last(m, bs, s, u, fs, (%sub.zero(m) : Ss.Above(_, bs, s, fs); a), q, z)

def chain.above(j: Nat, +i: Nat, +bs: P.Bls(), +s: Fl.Step, +m: Fl.Step, +fs: P.Fs(), +a: Ss.Above(Nat.sub(i, 1n), bs, s, fs), +q: {Fl.State.run(i, bs, s) == m : Fl.Step}, +z: Ss.Above(0n, bs, m, fs), b: Ss.Above(Nat.sub(j, 1n), bs, m, fs)) -> Ss.Above(Nat.sub(Nat.add(i, j), 1n), bs, s, fs):
  match j:
    case 0n:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Ss.Above(Nat.sub(_, 1n), bs, s, fs)
      a
    case 1n+(+k):
      %Equal.sym(Nat, Nat.add(i, 1n+k), 1n+Nat.add(i, k), K.add.succ(i, k)) : Ss.Above(Nat.sub(_, 1n), bs, s, fs)
      %Equal.sym(Nat, Nat.sub(Nat.add(i, k), 0n), Nat.add(i, k), sub.zero(Nat.add(i, k))) : Ss.Above(_, bs, s, fs)
      P.above.on(i, k, bs, s, m, fs, q, above.full(i, bs, s, m, fs, a, q, z), (%sub.zero(k) : Ss.Above(_, bs, m, fs); b))

# one way after another one, both above fs
def chain(+bs: P.Bls(), +s: Fl.Step, +m: Fl.Step, +t: Fl.Step, +fs: P.Fs(), a: T.Comes.above(bs, s, m, fs), +z: Ss.Above(0n, bs, m, fs), b: T.Comes.above(bs, m, t, fs)) -> T.Comes.above(bs, s, t, fs):
  (+i, (+q, +a0)) = a
  (+j, (+r, +b0)) = b
  (Nat.add(i, j), (Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, j), bs, s), Fl.State.run(j, bs, Fl.State.run(i, bs, s)), t, Rf.run.add(i, j, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(i, bs, s), m, q) : {Fl.State.run(j, bs, _) == t : Fl.Step}; r)),
    chain.above(j, i, bs, s, m, fs, a0, q, z, b0)))

def above.comes(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +fs: P.Fs(), a: T.Comes.above(bs, s, t, fs)) -> T.Comes(bs, s, t):
  (+n, (q, _)) = a
  (n, q)

# what stays above hs stays above the frames below it
def comes.down(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +hs: P.Fs(), +fs: P.Fs(), a: T.Comes.above(bs, s, t, hs), o: T.On(hs, fs)) -> T.Comes.above(bs, s, t, fs):
  (+n, (q, b)) = a
  (+js, +e) = o
  (n, (q, P.above.down(Nat.sub(n, 1n), bs, s, hs, js, fs, e, b)))

# The way inside a block
# ----------------------

def goes.first(n: Nat, +bs: P.Bls(), s: Fl.Step, +t: Fl.State, +fs: P.Fs(), h: Fg.Goes(n, bs, s, t), o: T.On(Ss.Step.frames(s), fs)) -> Ss.Above(0n, bs, s, fs):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +gs}}:
      on.over(gs, fs, o)
    case Fl.Step.done{+v}:
      W.no.goes(Ss.Above(0n, bs, Fl.Step.done{v}, fs), n, bs, v, t, h)
    case Fl.Step.stuck{}:
      Fg.goes.stuck(Ss.Above(0n, bs, Fl.Step.stuck{}, fs), n, bs, t, h)
    case Fl.Step.wrong{}:
      Fg.goes.not(Ss.Above(0n, bs, Fl.Step.wrong{}, fs), n, bs, t, h)

def path.down(s: Fl.Step, +n: Nat, +bs: P.Bls(), +t: Fl.State, +fs: P.Fs(), p: Ss.Path(n, bs, s, t), +z: Ss.Above(0n, bs, s, fs)) -> Ss.Above(n, bs, s, fs):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (_, a) = p
      P.above.kept(n, bs, Fl.Step.next{Fl.State{c, e, gs}}, fs, z, a)
    case Fl.Step.done{+v}:
      Empty.absurd(Ss.Above(n, bs, Fl.Step.done{v}, fs), z)
    case Fl.Step.stuck{}:
      Empty.absurd(Ss.Above(n, bs, Fl.Step.stuck{}, fs), z)
    case Fl.Step.wrong{}:
      Empty.absurd(Ss.Above(n, bs, Fl.Step.wrong{}, fs), z)

def next.run(+k: Nat, +bs: P.Bls(), +t: Fl.Step, u: Fl.State, q: {Fl.State.run(k, bs, t) == Fl.Step.next{u} : Fl.Step}) -> {Fl.State.run(1n+k, bs, t) == Fl.State.step(bs, u) : Fl.Step}:
  match u:
    case Fl.State{+c, +e, +gs}:
      P.next.run(k, bs, t, c, e, gs, q)

def path.run(+n: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.State, p: Ss.Path(n, bs, s, t)) -> {Fl.State.run(n, bs, s) == Fl.Step.next{t} : Fl.Step}:
  (q, _) = p
  q

# from s on inside of a block, to the state u whose step is t
def goes.above(+n: Nat, +bs: P.Bls(), +s: Fl.Step, +u: Fl.State, +t: Fl.Step, +fs: P.Fs(), +h: Fg.Goes(n, bs, s, u), o: T.On(Ss.Step.frames(s), fs), +e: {Fl.State.step(bs, u) == t : Fl.Step}) -> T.Comes.above(bs, s, t, fs):
  (1n+n, (Equal.trans(Fl.Step, Fl.State.run(1n+n, bs, s), Fl.State.step(bs, u), t, next.run(n, bs, s, u, path.run(n, bs, s, u, W.path(n, bs, s, u, h))), e),
    (%Equal.sym(Nat, Nat.sub(n, 0n), n, sub.zero(n)) : Ss.Above(_, bs, s, fs); path.down(s, n, bs, u, fs, W.path(n, bs, s, u, h), goes.first(n, bs, s, u, fs, h, o)))))

# The frames of a call at the end of a block
# ------------------------------------------

def Has(m: Maybe<&2, Ss.Call>, +fs: P.Fs()) -> Data:
  match m:
    case Some{d}:
      {T.Call.frames(d) == fs : P.Fs()}
    case None{}:
      Unit

def give.frames(+v: Fl.Val, fs: P.Fs()) -> {T.Call.frames(Ss.Give.call(v, fs)) == fs : P.Fs()}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      {==}

def map.has(m: A.MV(), +fs: P.Fs(), -k: Fl.Val -> Ss.Call, e: @+v: Fl.Val -> {T.Call.frames(k(v)) == fs : P.Fs()}) -> Has(Maybe.map(&2, Fl.Val, Ss.Call, k, m), fs):
  match m:
    case Some{+v}:
      e(v)
    case None{}:
      Unit{}

def bind.has(m: A.MV(), +fs: P.Fs(), -k: Fl.Val -> Maybe<&2, Ss.Call>, e: @+v: Fl.Val -> Has(k(v), fs)) -> Has(Maybe.bind(&2, Fl.Val, Ss.Call, m, k), fs):
  match m:
    case Some{+v}:
      e(v)
    case None{}:
      Unit{}

def eval.frames(b: Bool, v: Fl.Val, +fs: P.Fs()) -> {T.Call.frames(Ss.Eval.call(b, v, fs)) == fs : P.Fs()}:
  match b v:
    case True{} +v0:
      give.frames(v0, fs)
    case False{} Fl.Val.lab{+x}:
      {==}
    case False{} Fl.Val.rfl{}:
      {==}
    case False{} Fl.Val.opq{}:
      {==}
    case False{} Fl.Val.tup{+x, +y, +z}:
      {==}
    case False{} Fl.Val.ctor{+x, +y}:
      {==}
    case False{} Fl.Val.nat{+x}:
      {==}
    case False{} Fl.Val.u32{+x}:
      {==}
    case False{} Fl.Val.word{+x, +y}:
      {==}
    case False{} Fl.Val.odd{+x}:
      {==}
    case False{} Fl.Val.fun{+x, +y}:
      {==}
    case False{} Fl.Val.exp{+x, +y}:
      {==}
    case False{} Fl.Val.nil{}:
      {==}
    case False{} Fl.Val.con{+x, +y}:
      {==}

def app.has(+d: Bool, v: Fl.Val, +w: Fl.Val, +fs: P.Fs()) -> Has(Ss.App.call(d, v, w, fs), fs):
  match v:
    case Fl.Val.lab{+x}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+x, +y, +z}:
      Unit{}
    case Fl.Val.ctor{+x, +y}:
      Unit{}
    case Fl.Val.nat{+x}:
      Unit{}
    case Fl.Val.u32{+x}:
      Unit{}
    case Fl.Val.word{+x, +y}:
      Unit{}
    case Fl.Val.odd{+x}:
      Unit{}
    case Fl.Val.fun{+x, +y}:
      {==}
    case Fl.Val.exp{+x, +y}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+x, +y}:
      Unit{}

def min.has(s: Fl.Step, +fs: P.Fs()) -> Has(Ss.Min.call(s, fs), fs):
  match s:
    case Fl.Step.done{+v}:
      give.frames(v, fs)
    case Fl.Step.next{_}:
      Unit{}
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def tail.has(c: Fl.Code, +e: Fl.Val, +fs: P.Fs()) -> Has(Ss.Tail.call(Fl.State{c, e, fs}), fs):
  match c:
    case Fl.Code.ret{+a}:
      map.has(Fl.Atom.val(e, a), fs, v => Ss.Give.call(v, fs), +v => give.frames(v, fs))
    case Fl.Code.eval{+a}:
      map.has(Fl.Atom.val(e, a), fs, +v => Ss.Eval.call(Fl.Val.is_data(v), v, fs), +v => eval.frames(Fl.Val.is_data(v), v, fs))
    case Fl.Code.app{+d, +f, +x}:
      bind.has(Fl.Atom.val(e, f), fs, g => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, x), z => Ss.App.call(d, g, z, fs)), +g => bind.has(Fl.Atom.val(e, x), fs, z => Ss.App.call(d, g, z, fs), +z => app.has(d, g, z, fs)))
    case Fl.Code.apply{+t, +f, +p}:
      bind.has(Fl.Atom.val(e, f), fs, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t, g, xs, fs}, Fl.Atom.val(e, p)), +g => map.has(Fl.Atom.val(e, p), fs, xs => Ss.Call.apply{t, g, xs, fs}, +xs => {==}))
    case Fl.Code.jump{+f, +as}:
      map.has(Fl.Atom.vals(e, as), fs, vs => Ss.Call.block{f, Fl.Way.run{}, vs, fs}, +vs => {==})
    case Fl.Code.min{+a, +b}:
      bind.has(Fl.Atom.val(e, a), fs, x => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs)), +x => bind.has(Fl.Atom.val(e, b), fs, z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs), +z => min.has(Fl.Step.min(x, z, Nil{}, Nil{}), fs)))
    case Fl.Code.op{+o, +d}:
      Unit{}
    case Fl.Code.push{+a, +b, +d}:
      Unit{}
    case Fl.Code.open{+a, +d}:
      Unit{}
    case Fl.Code.split{+z, +a, +d}:
      Unit{}
    case Fl.Code.unpair{+a, +d}:
      Unit{}
    case Fl.Code.pair{+z, +a, +d}:
      Unit{}
    case Fl.Code.data{+a, +d}:
      Unit{}
    case Fl.Code.rfl{+a, +d}:
      Unit{}
    case Fl.Code.norm{+a, +d}:
      Unit{}
    case Fl.Code.mat{+a, +z, +h1, +m1}:
      Unit{}
    case Fl.Code.arm{+a, +z, +n1, +h1, +o1, +m1}:
      Unit{}
    case Fl.Code.more{+a, +h1, +m1}:
      Unit{}
    case Fl.Code.num{+z, +a, +h1, +m1}:
      Unit{}
    case Fl.Code.test{+z, +a, +b, +h1, +m1}:
      Unit{}
    case Fl.Code.len{+a, +h1, +m1}:
      Unit{}
    case Fl.Code.at{+a, +k1, +i1, +h1, +m1}:
      Unit{}
    case Fl.Code.put{+a, +k1, +i1, +x1, +h1, +m1}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

def frames.of(u: Fl.State) -> P.Fs():
  match u:
    case Fl.State{_, _, fs}:
      fs

# a call at the end of a block has the frames that are there
def tail.frames(u: Fl.State, +d: Ss.Call, e: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}) -> {T.Call.frames(d) == frames.of(u) : P.Fs()}:
  match u:
    case Fl.State{+c, +v, +fs}:
      (%e : Has(_, fs); tail.has(c, v, fs))

# as Block.law says it: u makes the call d, or it evaluates a value and d is Rt.eval of it. There is a call at the end of u, and it has the frames of d
def in.state(+v: Fl.Val, +fs: P.Fs()) -> Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(Th.Eval.state(v, fs)) == Some{e} : Maybe<&2, Ss.Call>}, {T.Call.frames(e) == T.Call.frames(Ss.Call.eval{v, fs}) : P.Fs()})):
  (Ss.Eval.call(Fl.Val.is_data(v), v, fs), ({==}, eval.frames(Fl.Val.is_data(v), v, fs)))

def in.tail(+u: Fl.State, +d: Ss.Call, h: Th.Ends.in(u, d)) -> Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(u) == Some{e} : Maybe<&2, Ss.Call>}, {T.Call.frames(e) == T.Call.frames(d) : P.Fs()})):
  match h:
    case Inl{+t}:
      (d, (t, {==}))
    case Inr{Tuple{+v, Tuple{+fs, Tuple{+e1, +e2}}}}:
      %Equal.sym(Fl.State, u, Th.Eval.state(v, fs), e1) : Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(_) == Some{e} : Maybe<&2, Ss.Call>}, {T.Call.frames(e) == T.Call.frames(d) : P.Fs()}))
      %Equal.sym(Ss.Call, d, Ss.Call.eval{v, fs}, e2) : Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(Th.Eval.state(v, fs)) == Some{e} : Maybe<&2, Ss.Call>}, {T.Call.frames(e) == T.Call.frames(_) : P.Fs()}))
      in.state(v, fs)

def in.frames.of(+u: Fl.State, +d: Ss.Call, h: Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(u) == Some{e} : Maybe<&2, Ss.Call>}, {T.Call.frames(e) == T.Call.frames(d) : P.Fs()}))) -> {T.Call.frames(d) == frames.of(u) : P.Fs()}:
  (+e, (+t, +q)) = h
  %q : {_ == frames.of(u) : P.Fs()}
  tail.frames(u, e, t)

def in.frames(+u: Fl.State, +d: Ss.Call, h: Th.Ends.in(u, d)) -> {T.Call.frames(d) == frames.of(u) : P.Fs()}:
  in.frames.of(u, d, in.tail(u, d, h))

def Calls(m: Maybe<&2, Ss.Call>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def leaver.of(c: Fl.Code, +e: Fl.Val, +fs: P.Fs(), h: A.T(Calls(Ss.Tail.call(Fl.State{c, e, fs})))) -> A.T(Ex.Leaver(c)):
  match c:
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.jump{_, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.op{+o, +d}:
      K.ff({Ex.Leaver(Fl.Code.op{o, d}) == True{} : Bool}, h)
    case Fl.Code.push{+a, +b, +d}:
      K.ff({Ex.Leaver(Fl.Code.push{a, b, d}) == True{} : Bool}, h)
    case Fl.Code.open{+a, +d}:
      K.ff({Ex.Leaver(Fl.Code.open{a, d}) == True{} : Bool}, h)
    case Fl.Code.split{+z, +a, +d}:
      K.ff({Ex.Leaver(Fl.Code.split{z, a, d}) == True{} : Bool}, h)
    case Fl.Code.unpair{+a, +d}:
      K.ff({Ex.Leaver(Fl.Code.unpair{a, d}) == True{} : Bool}, h)
    case Fl.Code.pair{+z, +a, +d}:
      K.ff({Ex.Leaver(Fl.Code.pair{z, a, d}) == True{} : Bool}, h)
    case Fl.Code.data{+a, +d}:
      K.ff({Ex.Leaver(Fl.Code.data{a, d}) == True{} : Bool}, h)
    case Fl.Code.rfl{+a, +d}:
      K.ff({Ex.Leaver(Fl.Code.rfl{a, d}) == True{} : Bool}, h)
    case Fl.Code.norm{+a, +d}:
      K.ff({Ex.Leaver(Fl.Code.norm{a, d}) == True{} : Bool}, h)
    case Fl.Code.mat{+a, +z, +h1, +m1}:
      K.ff({Ex.Leaver(Fl.Code.mat{a, z, h1, m1}) == True{} : Bool}, h)
    case Fl.Code.arm{+a, +z, +n1, +h1, +o1, +m1}:
      K.ff({Ex.Leaver(Fl.Code.arm{a, z, n1, h1, o1, m1}) == True{} : Bool}, h)
    case Fl.Code.more{+a, +h1, +m1}:
      K.ff({Ex.Leaver(Fl.Code.more{a, h1, m1}) == True{} : Bool}, h)
    case Fl.Code.num{+z, +a, +h1, +m1}:
      K.ff({Ex.Leaver(Fl.Code.num{z, a, h1, m1}) == True{} : Bool}, h)
    case Fl.Code.test{+z, +a, +b, +h1, +m1}:
      K.ff({Ex.Leaver(Fl.Code.test{z, a, b, h1, m1}) == True{} : Bool}, h)
    case Fl.Code.len{+a, +h1, +m1}:
      K.ff({Ex.Leaver(Fl.Code.len{a, h1, m1}) == True{} : Bool}, h)
    case Fl.Code.at{+a, +k1, +i1, +h1, +m1}:
      K.ff({Ex.Leaver(Fl.Code.at{a, k1, i1, h1, m1}) == True{} : Bool}, h)
    case Fl.Code.put{+a, +k1, +i1, +x1, +h1, +m1}:
      K.ff({Ex.Leaver(Fl.Code.put{a, k1, i1, x1, h1, m1}) == True{} : Bool}, h)
    case Fl.Code.stuck{}:
      {==}

def tail.leaves(u: Fl.State, +d: Ss.Call, e: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}) -> A.T(Ex.Leaver(W.Code.of(u))):
  match u:
    case Fl.State{+c, +v, +fs}:
      leaver.of(c, v, fs, (%Equal.sym(Maybe<&2, Ss.Call>, Ss.Tail.call(Fl.State{c, v, fs}), Some{d}, e) : A.T(Calls(_)); {==}))

def in.leaves.of(+u: Fl.State, +d: Ss.Call, h: Hp.Ex(Ss.Call, e => Gc.And({Ss.Tail.call(u) == Some{e} : Maybe<&2, Ss.Call>}, {T.Call.frames(e) == T.Call.frames(d) : P.Fs()}))) -> A.T(Ex.Leaver(W.Code.of(u))):
  (+e, (+t, _)) = h
  tail.leaves(u, e, t)

def in.leaves(+u: Fl.State, +d: Ss.Call, h: Th.Ends.in(u, d)) -> A.T(Ex.Leaver(W.Code.of(u))):
  in.leaves.of(u, d, in.tail(u, d, h))


def state.frames(-s: Fl.Step, u: Fl.State, +fs: P.Fs(), e: {s == Fl.Step.next{u} : Fl.Step}, a: Ss.Above(0n, Nil{}, s, fs)) -> T.On(frames.of(u), fs):
  match u:
    case Fl.State{+c, +v, +gs}:
      over.on(gs, fs, (%e : Ss.Above(0n, Nil{}, _, fs); a))
