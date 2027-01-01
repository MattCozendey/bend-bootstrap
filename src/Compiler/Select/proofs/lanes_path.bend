# selection: a hop of Flow from one call to the next is the same for all frames that wait below
# ==========================================================================================
#
# The path of sim_spec.bend stays above the frames that wait (sim_path.bend). So it does not look at them, and Flow makes the
# same hop on all others: Goes of lanes_spec.bend.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Native/proofs/alike.bend as A
import ../../Native/proofs/acts.bend as Ac
import ../../Native/proofs/exits.bend as Ex
import ../../Native/proofs/one.bend as Oc
import ../../Native/proofs/calls.bend as Cc
import ../../Native/proofs/waits.bend as Wt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./run_flow.bend as Rf
import ./sim_spec.bend as Ss
import ./sim_path.bend as P
import ./lanes_spec.bend as L
import ./lanes_calls.bend as C

# One step of a code
# ------------------

# the step of c with e, whatever frames are below js
def Steps(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs()) -> Type:
  Sigma<Ex.Out, o => (@+f: Fl.Frame -> @+fs: P.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == Ex.Out.step(bs, o, f, fs) : Fl.Step})>

def act.steps(o: Ac.Act, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), g: @+fs: P.Fs() -> {Fl.State.step(bs, Fl.State{c, e, fs}) == Ac.Act.step(o, e, fs) : Fl.Step}) -> Steps(bs, c, e, js):
  match o:
    case Ac.Act.stay{+c2}:
      (Ex.Out.on{c2, e, js}, +f => +fs => g(Ex.Below(js, f, fs)))
    case Ac.Act.bind{+c2, +vs}:
      (Ex.Out.on{c2, Fl.Val.append(e, vs), js}, +f => +fs => g(Ex.Below(js, f, fs)))
    case Ac.Act.stuck{}:
      (Ex.Out.stuck{}, +f => +fs => g(Ex.Below(js, f, fs)))
    case Ac.Act.wrong{}:
      (Ex.Out.wrong{}, +f => +fs => g(Ex.Below(js, f, fs)))

def inner.steps(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), i: Ac.Instr(bs, c, Nil{}, e, c0 => k0 => Ac.Good(Ac.Want.kid{c}, c0, k0))) -> Steps(bs, c, e, js):
  (o, r) = i
  (_, g) = r
  act.steps(o, bs, c, e, js, +fs => g(e, A.same.refl(Nil{}, e), fs))

def leaves.steps(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), h: Ex.Leaves(bs, c, Nil{}, e, js)) -> Steps(bs, c, e, js):
  (o, g) = h
  (o, +f => +fs => g(e, A.same.refl(Nil{}, e), f, fs))

def push.steps(m: A.MV(), +bs: P.Bls(), +g: Nt.Fn, +d: Fl.Code, +e: Fl.Val, +js: P.Fs()) -> Ex.Outs(bs, js, fs => Fl.Step.with(m, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, fs}}})):
  match m:
    case Some{+vs}:
      (Ex.Out.on{d, e, Con{Fl.Frame{g, vs}, js}}, +f => +fs => {==})
    case None{}:
      (Ex.Out.wrong{}, +f => +fs => {==})

def leaver.steps(c: Fl.Code, +bs: P.Bls(), +e: Fl.Val, +js: P.Fs(), t: A.T(Ex.Leaver(c))) -> Steps(bs, c, e, js):
  match c:
    case Fl.Code.ret{+a}:
      leaves.steps(bs, Fl.Code.ret{a}, e, js, Ex.ret.leaves(bs, Nil{}, e, js, a, Oc.atom.nil(a)))
    case Fl.Code.eval{+a}:
      leaves.steps(bs, Fl.Code.eval{a}, e, js, Ex.eval.leaves(bs, Nil{}, e, js, a, Oc.atom.nil(a)))
    case Fl.Code.app{+d, +a, +b}:
      leaves.steps(bs, Fl.Code.app{d, a, b}, e, js, Ex.app.leaves(bs, Nil{}, e, js, d, a, b, K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(b, Nil{}), Oc.atom.nil(a), Oc.atom.nil(b))))
    case Fl.Code.apply{+d, +a, +b}:
      leaves.steps(bs, Fl.Code.apply{d, a, b}, e, js, Ex.apply.leaves(bs, Nil{}, e, js, d, a, b, K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(b, Nil{}), Oc.atom.nil(a), Oc.atom.nil(b))))
    case Fl.Code.jump{+g, +as}:
      leaves.steps(bs, Fl.Code.jump{g, as}, e, js, Ex.jump.leaves(bs, Nil{}, e, js, g, as, Oc.atoms.nil(as)))
    case Fl.Code.min{+a, +b}:
      leaves.steps(bs, Fl.Code.min{a, b}, e, js, Ex.min.leaves(bs, Nil{}, e, js, a, b, K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(b, Nil{}), Oc.atom.nil(a), Oc.atom.nil(b))))
    case Fl.Code.stuck{}:
      (Ex.Out.stuck{}, +f => +fs => {==})
    case Fl.Code.push{+g, +as, +d}:
      K.ff(Steps(bs, Fl.Code.push{g, as, d}, e, js), t)
    case Fl.Code.op{+a, +b}:
      K.ff(Steps(bs, Fl.Code.op{a, b}, e, js), t)
    case Fl.Code.open{+a, +b}:
      K.ff(Steps(bs, Fl.Code.open{a, b}, e, js), t)
    case Fl.Code.split{+a, +b, +d}:
      K.ff(Steps(bs, Fl.Code.split{a, b, d}, e, js), t)
    case Fl.Code.unpair{+a, +b}:
      K.ff(Steps(bs, Fl.Code.unpair{a, b}, e, js), t)
    case Fl.Code.pair{+a, +b, +d}:
      K.ff(Steps(bs, Fl.Code.pair{a, b, d}, e, js), t)
    case Fl.Code.data{+a, +b}:
      K.ff(Steps(bs, Fl.Code.data{a, b}, e, js), t)
    case Fl.Code.rfl{+a, +b}:
      K.ff(Steps(bs, Fl.Code.rfl{a, b}, e, js), t)
    case Fl.Code.mat{+a, +b, +d, +g}:
      K.ff(Steps(bs, Fl.Code.mat{a, b, d, g}, e, js), t)
    case Fl.Code.norm{+a, +b}:
      K.ff(Steps(bs, Fl.Code.norm{a, b}, e, js), t)
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m}:
      K.ff(Steps(bs, Fl.Code.arm{a, b, d, g, h, m}, e, js), t)
    case Fl.Code.more{+a, +b, +d}:
      K.ff(Steps(bs, Fl.Code.more{a, b, d}, e, js), t)
    case Fl.Code.num{+a, +b, +d, +g}:
      K.ff(Steps(bs, Fl.Code.num{a, b, d, g}, e, js), t)
    case Fl.Code.test{+a, +b, +d, +g, +h}:
      K.ff(Steps(bs, Fl.Code.test{a, b, d, g, h}, e, js), t)
    case Fl.Code.len{+a, +b, +d}:
      K.ff(Steps(bs, Fl.Code.len{a, b, d}, e, js), t)
    case Fl.Code.at{+a, +b, +d, +g, +h}:
      K.ff(Steps(bs, Fl.Code.at{a, b, d, g, h}, e, js), t)
    case Fl.Code.put{+a, +b, +d, +g, +h, +m}:
      K.ff(Steps(bs, Fl.Code.put{a, b, d, g, h, m}, e, js), t)

def way.steps(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), w: P.Way(c)) -> Steps(bs, c, e, js):
  match w:
    case Inl{Tuple{+t, _}}:
      inner.steps(bs, c, e, js, Ac.inner(bs, Nil{}, e, Ac.Want.kid{c}, c, t, Wt.nexts.kid(c)))
    case Inr{Inl{+t}}:
      leaver.steps(c, bs, e, js, t)
    case Inr{Inr{Tuple{+g, Tuple{+as, Tuple{+d, +q}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{g, as, d}, q) : Steps(bs, _, e, js)
      push.steps(Fl.Atom.vals(e, as), bs, g, d, e, js)

def steps.out(-bs: P.Bls(), -c: Fl.Code, -e: Fl.Val, -js: P.Fs(), h: Steps(bs, c, e, js)) -> Ex.Out:
  (o, _) = h
  o

def steps.at(-bs: P.Bls(), -c: Fl.Code, -e: Fl.Val, -js: P.Fs(), h: Steps(bs, c, e, js), +f: Fl.Frame, +fs: P.Fs()) ->
  {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == Ex.Out.step(bs, steps.out(bs, c, e, js, h), f, fs) : Fl.Step}:
  (_, g) = h
  g(f, fs)

# what c does with e
def Does(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs()) -> Ex.Out:
  steps.out(bs, c, e, js, way.steps(bs, c, e, js, P.way(c)))

def does(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +f: Fl.Frame, +fs: P.Fs()) -> {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == Ex.Out.step(bs, Does(bs, c, e, js), f, fs) : Fl.Step}:
  steps.at(bs, c, e, js, way.steps(bs, c, e, js, P.way(c)), f, fs)

# A path above the frames
# -----------------------

def above.first(i: Nat, +bs: P.Bls(), t: Fl.Step, +fs: P.Fs(), a: Ss.Above(i, bs, t, fs)) -> P.More(bs, t, fs):
  match i t:
    case 0n Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (+js, q) = a
      (c, (e, (js, Equal.cong(P.Fs(), Fl.Step, z => Fl.Step.next{Fl.State{c, e, z}}, gs, P.On(js, fs), q))))
    case 1n+_ Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (b, _) = a
      (+js, q) = b
      (c, (e, (js, Equal.cong(P.Fs(), Fl.Step, z => Fl.Step.next{Fl.State{c, e, z}}, gs, P.On(js, fs), q))))
    case 0n Fl.Step.done{+v}:
      Empty.absurd(P.More(bs, Fl.Step.done{v}, fs), a)
    case 0n Fl.Step.stuck{}:
      Empty.absurd(P.More(bs, Fl.Step.stuck{}, fs), a)
    case 0n Fl.Step.wrong{}:
      Empty.absurd(P.More(bs, Fl.Step.wrong{}, fs), a)
    case 1n+_ Fl.Step.done{+v}:
      Empty.absurd(P.More(bs, Fl.Step.done{v}, fs), a)
    case 1n+_ Fl.Step.stuck{}:
      Empty.absurd(P.More(bs, Fl.Step.stuck{}, fs), a)
    case 1n+_ Fl.Step.wrong{}:
      Empty.absurd(P.More(bs, Fl.Step.wrong{}, fs), a)

def Step.code(t: Fl.Step) -> Fl.Code:
  match t:
    case Fl.Step.next{Fl.State{c, _, _}}:
      c
    case _:
      Fl.Code.stuck{}

def Step.env(t: Fl.Step) -> Fl.Val:
  match t:
    case Fl.Step.next{Fl.State{_, e, _}}:
      e
    case _:
      Fl.Val.nil{}

def rest(fs: P.Fs()) -> P.Fs():
  match fs:
    case Nil{}:
      Nil{}
    case Con{_, gs}:
      gs

def head(fs: P.Fs(), d: Fl.Frame) -> Fl.Frame:
  match fs:
    case Nil{}:
      d
    case Con{f, _}:
      f

# the frames above f and fs are what is there without them
def same.top(js: P.Fs(), ks: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +q: {Ex.Below(js, f, fs) == Ex.Below(ks, f, fs) : P.Fs()}) -> {js == ks : P.Fs()}:
  match js ks:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+k, +ks0}:
      Cc.not.less({Nil{} == Con{k, ks0} : P.Fs()}, ks0, f, fs, Equal.sym(P.Fs(), fs, Ex.Below(ks0, f, fs), Equal.cong(P.Fs(), P.Fs(), z => rest(z), Con{f, fs}, Con{k, Ex.Below(ks0, f, fs)}, q)))
    case Con{+j, +js0} Nil{}:
      Cc.not.less({Con{j, js0} == Nil{} : P.Fs()}, js0, f, fs, Equal.cong(P.Fs(), P.Fs(), z => rest(z), Con{j, Ex.Below(js0, f, fs)}, Con{f, fs}, q))
    case Con{+j, +js0} Con{+k, +ks0}:
      %Equal.cong(P.Fs(), Fl.Frame, z => head(z, f), Con{j, Ex.Below(js0, f, fs)}, Con{k, Ex.Below(ks0, f, fs)}, q) : {Con{j, js0} == Con{_, ks0} : P.Fs()}
      Equal.cong(P.Fs(), P.Fs(), z => Con{j, z}, js0, ks0, same.top(js0, ks0, f, fs, Equal.cong(P.Fs(), P.Fs(), z => rest(z), Con{j, Ex.Below(js0, f, fs)}, Con{k, Ex.Below(ks0, f, fs)}, q)))

# two states that are one on f and fs are one on all frames
def same.all(+c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +d: Fl.Code, +u: Fl.Val, +ks: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +q: {P.At(c, e, js, Con{f, fs}) == P.At(d, u, ks, Con{f, fs}) : Fl.Step}, +gs: P.Fs()) ->
  {P.At(c, e, js, gs) == P.At(d, u, ks, gs) : Fl.Step}:
  %Equal.cong(Fl.Step, Fl.Code, z => Step.code(z), P.At(c, e, js, Con{f, fs}), P.At(d, u, ks, Con{f, fs}), q) : {P.At(c, e, js, gs) == P.At(_, u, ks, gs) : Fl.Step}
  %Equal.cong(Fl.Step, Fl.Val, z => Step.env(z), P.At(c, e, js, Con{f, fs}), P.At(d, u, ks, Con{f, fs}), q) : {P.At(c, e, js, gs) == P.At(c, _, ks, gs) : Fl.Step}
  %same.top(js, ks, f, fs, Equal.cong(Fl.Step, P.Fs(), z => Ss.Step.frames(z), P.At(c, e, js, Con{f, fs}), P.At(d, u, ks, Con{f, fs}), q)) : {P.At(c, e, js, gs) == P.At(c, e, _, gs) : Fl.Step}
  {==}

def no.stuck(-G: Type, i: Nat, -bs: P.Bls(), -fs: P.Fs(), a: Ss.Above(i, bs, Fl.Step.stuck{}, fs)) -> G:
  match i:
    case 0n:
      Empty.absurd(G, a)
    case 1n+_:
      Empty.absurd(G, a)

def no.wrong(-G: Type, i: Nat, -bs: P.Bls(), -fs: P.Fs(), a: Ss.Above(i, bs, Fl.Step.wrong{}, fs)) -> G:
  match i:
    case 0n:
      Empty.absurd(G, a)
    case 1n+_:
      Empty.absurd(G, a)

def Ends.at(+i: Nat, +bs: P.Bls(), +o: Ex.Out, +d: Fl.Code, +u: Fl.Val, +ks: P.Fs(), +g: Fl.Frame, +gs: P.Fs()) -> Data:
  {Fl.State.run(i, bs, Ex.Out.step(bs, o, g, gs)) == P.At(d, u, ks, Con{g, gs}) : Fl.Step}

# a path that stays above f and fs is the same on all other frames
def all(i: Nat, +bs: P.Bls(), o: Ex.Out, +d: Fl.Code, +u: Fl.Val, +ks: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), a: Ss.Above(i, bs, Ex.Out.step(bs, o, f, fs), Con{f, fs}), q: Ends.at(i, bs, o, d, u, ks, f, fs), +g: Fl.Frame, +gs: P.Fs()) ->
  Ends.at(i, bs, o, d, u, ks, g, gs):
  match i o:
    case 0n Ex.Out.on{+c, +e, +js}:
      same.all(c, e, js, d, u, ks, f, fs, q, Con{g, gs})
    case 1n+(+m) Ex.Out.on{+c, +e, +js}:
      (_, r) = a
      %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, g, gs)}), Ex.Out.step(bs, Does(bs, c, e, js), g, gs), does(bs, c, e, js, g, gs)) : {Fl.State.run(m, bs, _) == P.At(d, u, ks, Con{g, gs}) : Fl.Step}
      all(m, bs, Does(bs, c, e, js), d, u, ks, f, fs, (%does(bs, c, e, js, f, fs) : Ss.Above(m, bs, _, Con{f, fs}); r), (%does(bs, c, e, js, f, fs) : {Fl.State.run(m, bs, _) == P.At(d, u, ks, Con{f, fs}) : Fl.Step}; q), g, gs)
    case +n Ex.Out.back{+y}:
      Cc.more.not(Ends.at(n, bs, Ex.Out.back{y}, d, u, ks, g, gs), bs, Fl.Step.ret(bs, y, Con{f, fs}), y, f, fs, above.first(n, bs, Fl.Step.ret(bs, y, Con{f, fs}), Con{f, fs}, a), {==})
    case +n Ex.Out.stuck{}:
      no.stuck(Ends.at(n, bs, Ex.Out.stuck{}, d, u, ks, g, gs), n, bs, Con{f, fs}, a)
    case +n Ex.Out.wrong{}:
      no.wrong(Ends.at(n, bs, Ex.Out.wrong{}, d, u, ks, g, gs), n, bs, Con{f, fs}, a)

# The first step of a call
# ------------------------

def Starts(+bs: P.Bls(), +c: Ss.Call) -> Type:
  Sigma<Ex.Out, o => (@+f: Fl.Frame -> @+fs: P.Fs() -> {Ss.Call.step(bs, L.Call.over(c, Con{f, fs})) == Ex.Out.step(bs, o, f, fs) : Fl.Step})>

def block.outs(w: Fl.Way, +bs: P.Bls(), +js: P.Fs(), +f: Nt.Fn, +vs: Fl.Val) -> Ex.Outs(bs, js, fs => Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs)):
  match w:
    case Fl.Way.run{}:
      Ex.enter.outs(Fl.Block.find(bs, f), bs, js, Fl.Way.run{}, vs)
    case Fl.Way.fun{+d}:
      Ex.app.enter.outs(Fl.Block.find(bs, f), bs, js, d, vs)
    case Fl.Way.exp{}:
      Ex.enter.outs(Fl.Block.find(bs, f), bs, js, Fl.Way.exp{}, vs)
    case Fl.Way.frame{}:
      Ex.enter.outs(Fl.Block.find(bs, f), bs, js, Fl.Way.frame{}, vs)

def starts(+bs: P.Bls(), c: Ss.Call) -> Starts(bs, c):
  match c:
    case Ss.Call.done{+v}:
      (Ex.Out.back{v}, +f => +fs => C.give.step(bs, v, Con{f, fs}))
    case Ss.Call.block{+f, +w, +vs, +js}:
      block.outs(w, bs, js, f, vs)
    case Ss.Call.eval{+v, +js}:
      Ex.eval.outs(Fl.Val.is_data(v), bs, js, v)
    case Ss.Call.apply{+t, +f, +p, +js}:
      Ex.apply.outs(bs, js, t, f, p)
    case Ss.Call.call{+t, +q, +f, +x, +js}:
      Ex.apply.if.outs(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, js, f, x)

def starts.out(-bs: P.Bls(), -c: Ss.Call, h: Starts(bs, c)) -> Ex.Out:
  (o, _) = h
  o

def starts.at(-bs: P.Bls(), -c: Ss.Call, h: Starts(bs, c), +f: Fl.Frame, +fs: P.Fs()) -> {Ss.Call.step(bs, L.Call.over(c, Con{f, fs})) == Ex.Out.step(bs, starts.out(bs, c, h), f, fs) : Fl.Step}:
  (_, g) = h
  g(f, fs)

# The call at the end
# -------------------

def MC() -> Data:
  Maybe<&2, Ss.Call>

# the call m on the frames gs
def Over(m: MC(), +gs: P.Fs()) -> MC():
  Maybe.map(&2, Ss.Call, Ss.Call, c => L.Call.over(c, gs), m)

def map.over(m: A.MV(), +gs: P.Fs(), -k: Fl.Val -> Ss.Call, -h: Fl.Val -> Ss.Call, e: @+v: Fl.Val -> {k(v) == L.Call.over(h(v), gs) : Ss.Call}) ->
  {Maybe.map(&2, Fl.Val, Ss.Call, k, m) == Over(Maybe.map(&2, Fl.Val, Ss.Call, h, m), gs) : MC()}:
  match m:
    case Some{+v}:
      Equal.cong(Ss.Call, MC(), z => Some{z}, k(v), L.Call.over(h(v), gs), e(v))
    case None{}:
      {==}

def bind.over(m: A.MV(), +gs: P.Fs(), -k: Fl.Val -> MC(), -h: Fl.Val -> MC(), e: @+v: Fl.Val -> {k(v) == Over(h(v), gs) : MC()}) ->
  {Maybe.bind(&2, Fl.Val, Ss.Call, m, k) == Over(Maybe.bind(&2, Fl.Val, Ss.Call, m, h), gs) : MC()}:
  match m:
    case Some{+v}:
      e(v)
    case None{}:
      {==}

def give.over(+v: Fl.Val, +js: P.Fs(), +gs: P.Fs()) -> {Ss.Give.call(v, P.On(js, gs)) == L.Call.over(Ss.Give.call(v, js), gs) : Ss.Call}:
  Equal.sym(Ss.Call, L.Call.over(Ss.Give.call(v, js), gs), Ss.Give.call(v, P.On(js, gs)), C.give.on(v, js, gs))

def eval.over(b: Bool, v: Fl.Val, +js: P.Fs(), +gs: P.Fs()) -> {Ss.Eval.call(b, v, P.On(js, gs)) == L.Call.over(Ss.Eval.call(b, v, js), gs) : Ss.Call}:
  match b v:
    case True{} +v0:
      give.over(v0, js, gs)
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

def app.over(+d: Bool, v: Fl.Val, +w: Fl.Val, +js: P.Fs(), +gs: P.Fs()) -> {Ss.App.call(d, v, w, P.On(js, gs)) == Over(Ss.App.call(d, v, w, js), gs) : MC()}:
  match v:
    case Fl.Val.lab{+x}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+x, +y, +z}:
      {==}
    case Fl.Val.ctor{+x, +y}:
      {==}
    case Fl.Val.nat{+x}:
      {==}
    case Fl.Val.u32{+x}:
      {==}
    case Fl.Val.word{+x, +y}:
      {==}
    case Fl.Val.odd{+x}:
      {==}
    case Fl.Val.fun{+x, +y}:
      {==}
    case Fl.Val.exp{+x, +y}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+x, +y}:
      {==}

def min.over(s: Fl.Step, +js: P.Fs(), +gs: P.Fs()) -> {Ss.Min.call(s, P.On(js, gs)) == Over(Ss.Min.call(s, js), gs) : MC()}:
  match s:
    case Fl.Step.done{+v}:
      Equal.cong(Ss.Call, MC(), z => Some{z}, Ss.Give.call(v, P.On(js, gs)), L.Call.over(Ss.Give.call(v, js), gs), give.over(v, js, gs))
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

# the call at the end of a block does not look at the frames below
def tail.over(c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +gs: P.Fs()) -> {Ss.Tail.call(Fl.State{c, e, P.On(js, gs)}) == Over(Ss.Tail.call(Fl.State{c, e, js}), gs) : MC()}:
  match c:
    case Fl.Code.ret{+a}:
      map.over(Fl.Atom.val(e, a), gs, v => Ss.Give.call(v, P.On(js, gs)), v => Ss.Give.call(v, js), +v => give.over(v, js, gs))
    case Fl.Code.eval{+a}:
      map.over(Fl.Atom.val(e, a), gs, +v => Ss.Eval.call(Fl.Val.is_data(v), v, P.On(js, gs)), +v => Ss.Eval.call(Fl.Val.is_data(v), v, js), +v => eval.over(Fl.Val.is_data(v), v, js, gs))
    case Fl.Code.app{+d, +a, +b}:
      bind.over(Fl.Atom.val(e, a), gs, v => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), w => Ss.App.call(d, v, w, P.On(js, gs))), v => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), w => Ss.App.call(d, v, w, js)),
        +v => bind.over(Fl.Atom.val(e, b), gs, w => Ss.App.call(d, v, w, P.On(js, gs)), w => Ss.App.call(d, v, w, js), +w => app.over(d, v, w, js, gs)))
    case Fl.Code.apply{+d, +a, +b}:
      bind.over(Fl.Atom.val(e, a), gs, v => Maybe.map(&2, Fl.Val, Ss.Call, w => Ss.Call.apply{d, v, w, P.On(js, gs)}, Fl.Atom.val(e, b)), v => Maybe.map(&2, Fl.Val, Ss.Call, w => Ss.Call.apply{d, v, w, js}, Fl.Atom.val(e, b)),
        +v => map.over(Fl.Atom.val(e, b), gs, w => Ss.Call.apply{d, v, w, P.On(js, gs)}, w => Ss.Call.apply{d, v, w, js}, +w => {==}))
    case Fl.Code.jump{+g, +as}:
      map.over(Fl.Atom.vals(e, as), gs, v => Ss.Call.block{g, Fl.Way.run{}, v, P.On(js, gs)}, v => Ss.Call.block{g, Fl.Way.run{}, v, js}, +v => {==})
    case Fl.Code.min{+a, +b}:
      bind.over(Fl.Atom.val(e, a), gs, v => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), w => Ss.Min.call(Fl.Step.min(v, w, Nil{}, Nil{}), P.On(js, gs))),
        v => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), w => Ss.Min.call(Fl.Step.min(v, w, Nil{}, Nil{}), js)),
        +v => bind.over(Fl.Atom.val(e, b), gs, w => Ss.Min.call(Fl.Step.min(v, w, Nil{}, Nil{}), P.On(js, gs)), w => Ss.Min.call(Fl.Step.min(v, w, Nil{}, Nil{}), js), +w => min.over(Fl.Step.min(v, w, Nil{}, Nil{}), js, gs)))
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.push{_, _, _}:
      {==}
    case Fl.Code.op{_, _}:
      {==}
    case Fl.Code.open{_, _}:
      {==}
    case Fl.Code.split{_, _, _}:
      {==}
    case Fl.Code.unpair{_, _}:
      {==}
    case Fl.Code.pair{_, _, _}:
      {==}
    case Fl.Code.data{_, _}:
      {==}
    case Fl.Code.rfl{_, _}:
      {==}
    case Fl.Code.mat{_, _, _, _}:
      {==}
    case Fl.Code.norm{_, _}:
      {==}
    case Fl.Code.arm{_, _, _, _, _, _}:
      {==}
    case Fl.Code.more{_, _, _}:
      {==}
    case Fl.Code.num{_, _, _, _}:
      {==}
    case Fl.Code.test{_, _, _, _, _}:
      {==}
    case Fl.Code.len{_, _, _}:
      {==}
    case Fl.Code.at{_, _, _, _, _}:
      {==}
    case Fl.Code.put{_, _, _, _, _, _}:
      {==}

# the step t makes the call m
def Makes(+bs: P.Bls(), m: MC(), +t: Fl.Step) -> Data:
  match m:
    case Some{+c}:
      {t == Ss.Call.step(bs, c) : Fl.Step}
    case None{}:
      Unit

def map.makes(m: A.MV(), +bs: P.Bls(), -k: Fl.Val -> Fl.Step, -h: Fl.Val -> Ss.Call, e: @+v: Fl.Val -> {k(v) == Ss.Call.step(bs, h(v)) : Fl.Step}) -> Makes(bs, Maybe.map(&2, Fl.Val, Ss.Call, h, m), Fl.Step.with(m, k)):
  match m:
    case Some{+v}:
      e(v)
    case None{}:
      Unit{}

def two.makes(m: A.MV(), n: A.MV(), +bs: P.Bls(), -k: Fl.Val -> Fl.Val -> Fl.Step, -h: Fl.Val -> Fl.Val -> MC(), e: @+v: Fl.Val -> @+w: Fl.Val -> Makes(bs, h(v, w), k(v, w))) ->
  Makes(bs, Maybe.bind(&2, Fl.Val, Ss.Call, m, v => Maybe.bind(&2, Fl.Val, Ss.Call, n, w => h(v, w))), Fl.Step.with2(m, n, k)):
  match m n:
    case Some{+v} Some{+w}:
      e(v, w)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def apply.makes(m: A.MV(), n: A.MV(), +bs: P.Bls(), +d: Bool, +fs: P.Fs()) ->
  Makes(bs, Maybe.bind(&2, Fl.Val, Ss.Call, m, v => Maybe.map(&2, Fl.Val, Ss.Call, w => Ss.Call.apply{d, v, w, fs}, n)), Fl.Step.with2(m, n, v => w => Fl.Step.apply(bs, d, v, w, fs))):
  match m n:
    case Some{+v} Some{+w}:
      {==}
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def ret.makes(+bs: P.Bls(), +v: Fl.Val, +fs: P.Fs()) -> {Fl.Step.ret(bs, v, fs) == Ss.Call.step(bs, Ss.Give.call(v, fs)) : Fl.Step}:
  Equal.sym(Fl.Step, Ss.Call.step(bs, Ss.Give.call(v, fs)), Fl.Step.ret(bs, v, fs), C.give.step(bs, v, fs))

def eval.makes(b: Bool, v: Fl.Val, +bs: P.Bls(), +fs: P.Fs(), +e: {Fl.Val.is_data(v) == b : Bool}) -> {Fl.Step.eval.if(b, bs, v, fs) == Ss.Call.step(bs, Ss.Eval.call(b, v, fs)) : Fl.Step}:
  match b v:
    case True{} +v0:
      ret.makes(bs, v0, fs)
    case False{} Fl.Val.lab{+x}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.lab{x}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.lab{x}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.lab{x}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.rfl{}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.rfl{}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.rfl{}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.rfl{}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.opq{}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.opq{}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.opq{}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.opq{}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.tup{+x, +y, +z}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.tup{x, y, z}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.tup{x, y, z}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.tup{x, y, z}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.ctor{+x, +y}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.ctor{x, y}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.ctor{x, y}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.ctor{x, y}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.nat{+x}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.nat{x}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.nat{x}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.nat{x}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.u32{+x}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.u32{x}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.u32{x}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.u32{x}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.word{+x, +y}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.word{x, y}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.word{x, y}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.word{x, y}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.odd{+x}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.odd{x}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.odd{x}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.odd{x}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.fun{+x, +y}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.fun{x, y}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.fun{x, y}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.fun{x, y}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.exp{+x, +y}:
      {==}
    case False{} Fl.Val.nil{}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.nil{}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.nil{}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.nil{}, fs) : Fl.Step}
      {==}
    case False{} Fl.Val.con{+x, +y}:
      %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.con{x, y}), False{}, e) : {Fl.Step.eval.if(False{}, bs, Fl.Val.con{x, y}, fs) == Fl.Step.eval.if(_, bs, Fl.Val.con{x, y}, fs) : Fl.Step}
      {==}

def app.makes(+d: Bool, v: Fl.Val, +w: Fl.Val, +bs: P.Bls(), +fs: P.Fs()) -> Makes(bs, Ss.App.call(d, v, w, fs), Fl.Step.app(bs, d, v, w, fs)):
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

def meet.makes(m: Maybe<Bk.Term>, +bs: P.Bls(), +fs: P.Fs()) -> Makes(bs, Ss.Min.call(Fl.Step.min.of(m, Nil{}, Nil{}), fs), Fl.Step.min.of(m, bs, fs)):
  match m:
    case None{}:
      Unit{}
    case Some{Bk.Term.Var{_}}:
      Unit{}
    case Some{Bk.Term.Ref{_}}:
      Unit{}
    case Some{Bk.Term.Ann{_, _}}:
      Unit{}
    case Some{Bk.Term.Let{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Typ{_}}:
      Unit{}
    case Some{Bk.Term.Min{_, _}}:
      Unit{}
    case Some{Bk.Term.All{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Lam{_, _}}:
      Unit{}
    case Some{Bk.Term.App{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Sig{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Tup{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Prj{_}}:
      Unit{}
    case Some{Bk.Term.Enu{_}}:
      Unit{}
    case Some{Bk.Term.Lab{+k}}:
      ret.makes(bs, Fl.Val.lab{k}, fs)
    case Some{Bk.Term.Mat{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Efq{}}:
      Unit{}
    case Some{Bk.Term.Eql{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Rfl{}}:
      Unit{}
    case Some{Bk.Term.Rwt{_, _, _}}:
      Unit{}

def min.makes(v: Fl.Val, w: Fl.Val, +bs: P.Bls(), +fs: P.Fs()) -> Makes(bs, Ss.Min.call(Fl.Step.min(v, w, Nil{}, Nil{}), fs), Fl.Step.min(v, w, bs, fs)):
  match v w:
    case Fl.Val.lab{+i} Fl.Val.lab{+j}:
      meet.makes(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, fs)
    case Fl.Val.lab{_} Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.opq{}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.nil{}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.con{_, _}:
      Unit{}
    case Fl.Val.rfl{} _:
      Unit{}
    case Fl.Val.opq{} _:
      Unit{}
    case Fl.Val.tup{_, _, _} _:
      Unit{}
    case Fl.Val.ctor{_, _} _:
      Unit{}
    case Fl.Val.nat{_} _:
      Unit{}
    case Fl.Val.u32{_} _:
      Unit{}
    case Fl.Val.word{_, _} _:
      Unit{}
    case Fl.Val.odd{_} _:
      Unit{}
    case Fl.Val.fun{_, _} _:
      Unit{}
    case Fl.Val.exp{_, _} _:
      Unit{}
    case Fl.Val.nil{} _:
      Unit{}
    case Fl.Val.con{_, _} _:
      Unit{}

# at the end of a block Flow makes the call that Tail.call names
def tail.makes(c: Fl.Code, +e: Fl.Val, +fs: P.Fs(), +bs: P.Bls()) -> Makes(bs, Ss.Tail.call(Fl.State{c, e, fs}), Fl.State.step.of(bs, Fl.State{c, e, fs})):
  match c:
    case Fl.Code.ret{+a}:
      map.makes(Fl.Atom.val(e, a), bs, v => Fl.Step.ret(bs, v, fs), v => Ss.Give.call(v, fs), +v => ret.makes(bs, v, fs))
    case Fl.Code.eval{+a}:
      map.makes(Fl.Atom.val(e, a), bs, v => Fl.Step.eval(bs, v, fs), +v => Ss.Eval.call(Fl.Val.is_data(v), v, fs), +v => eval.makes(Fl.Val.is_data(v), v, bs, fs, {==}))
    case Fl.Code.app{+d, +a, +b}:
      two.makes(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, v => w => Fl.Step.app(bs, d, v, w, fs), v => w => Ss.App.call(d, v, w, fs), +v => +w => app.makes(d, v, w, bs, fs))
    case Fl.Code.apply{+d, +a, +b}:
      apply.makes(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, d, fs)
    case Fl.Code.jump{+g, +as}:
      map.makes(Fl.Atom.vals(e, as), bs, v => Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, v, fs), v => Ss.Call.block{g, Fl.Way.run{}, v, fs}, +v => {==})
    case Fl.Code.min{+a, +b}:
      two.makes(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, v => w => Fl.Step.min(v, w, bs, fs), v => w => Ss.Min.call(Fl.Step.min(v, w, Nil{}, Nil{}), fs), +v => +w => min.makes(v, w, bs, fs))
    case Fl.Code.stuck{}:
      Unit{}
    case Fl.Code.push{_, _, _}:
      Unit{}
    case Fl.Code.op{_, _}:
      Unit{}
    case Fl.Code.open{_, _}:
      Unit{}
    case Fl.Code.split{_, _, _}:
      Unit{}
    case Fl.Code.unpair{_, _}:
      Unit{}
    case Fl.Code.pair{_, _, _}:
      Unit{}
    case Fl.Code.data{_, _}:
      Unit{}
    case Fl.Code.rfl{_, _}:
      Unit{}
    case Fl.Code.mat{_, _, _, _}:
      Unit{}
    case Fl.Code.norm{_, _}:
      Unit{}
    case Fl.Code.arm{_, _, _, _, _, _}:
      Unit{}
    case Fl.Code.more{_, _, _}:
      Unit{}
    case Fl.Code.num{_, _, _, _}:
      Unit{}
    case Fl.Code.test{_, _, _, _, _}:
      Unit{}
    case Fl.Code.len{_, _, _}:
      Unit{}
    case Fl.Code.at{_, _, _, _, _}:
      Unit{}
    case Fl.Code.put{_, _, _, _, _, _}:
      Unit{}

# whether a code may make its step does not hang on the frames below, when there are some
def fine.all(c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +g: Fl.Frame, +gs: P.Fs()) -> {Fl.State.is_fine(Fl.State{c, e, Ex.Below(js, g, gs)}) == Fl.State.is_fine(Fl.State{c, e, Ex.Below(js, f, fs)}) : Bool}:
  match c:
    case Fl.Code.ret{+a}:
      Equal.trans(Bool, Fl.Ret.is_fine(e, a, Ex.Below(js, g, gs)), True{}, Fl.Ret.is_fine(e, a, Ex.Below(js, f, fs)), Ex.ret.fine(js, e, a, g, gs), Equal.sym(Bool, Fl.Ret.is_fine(e, a, Ex.Below(js, f, fs)), True{}, Ex.ret.fine(js, e, a, f, fs)))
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
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.push{_, _, _}:
      {==}
    case Fl.Code.op{_, _}:
      {==}
    case Fl.Code.open{_, _}:
      {==}
    case Fl.Code.split{_, _, _}:
      {==}
    case Fl.Code.unpair{_, _}:
      {==}
    case Fl.Code.pair{_, _, _}:
      {==}
    case Fl.Code.data{_, _}:
      {==}
    case Fl.Code.rfl{_, _}:
      {==}
    case Fl.Code.mat{_, _, _, _}:
      {==}
    case Fl.Code.norm{_, _}:
      {==}
    case Fl.Code.arm{_, _, _, _, _, _}:
      {==}
    case Fl.Code.more{_, _, _}:
      {==}
    case Fl.Code.num{_, _, _, _}:
      {==}
    case Fl.Code.test{_, _, _, _, _}:
      {==}
    case Fl.Code.len{_, _, _}:
      {==}
    case Fl.Code.at{_, _, _, _, _}:
      {==}
    case Fl.Code.put{_, _, _, _, _, _}:
      {==}

def fine.step(+bs: P.Bls(), +s: Fl.State, h: A.T(Fl.State.is_fine(s))) -> {Fl.State.step(bs, s) == Fl.State.step.of(bs, s) : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(s), True{}, h) : {Fl.State.step.if(_, bs, s) == Fl.State.step.of(bs, s) : Fl.Step}
  {==}

def is_none(m: MC()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def makes.at(+bs: P.Bls(), m: MC(), +c: Ss.Call, +t: Fl.Step, q: {m == Some{c} : MC()}, h: Makes(bs, m, t)) -> {t == Ss.Call.step(bs, c) : Fl.Step}:
  match m:
    case Some{+d}:
      %K.some.inj(Ss.Call, d, c, q) : {t == Ss.Call.step(bs, _) : Fl.Step}
      h
    case None{}:
      K.ft({t == Ss.Call.step(bs, c) : Fl.Step}, Equal.cong(MC(), Bool, z => is_none(z), None{}, Some{c}, q))

# A hop
# -----

# the call that Flow comes to from c in 1+i steps
def Hop(+bs: P.Bls(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: P.Fs()) -> Type:
  Sigma<Ss.Call, d0 => ({d == L.Call.over(d0, fs) : Ss.Call} & L.Goes(bs, i, c, d0, fs))>

def goes.at(+bs: P.Bls(), +i: Nat, +c: Ss.Call, +d0: Ss.Call, +f: Fl.Frame, +fs: P.Fs(), +k: Fl.Code, +e: Fl.Val, +ks: P.Fs(), +g: Fl.Frame, +gs: P.Fs(),
  +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})), Con{f, fs}), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == P.At(k, e, ks, Con{f, fs}) : Fl.Step},
  +fine: A.T(Fl.State.is_fine(Fl.State{k, e, Ex.Below(ks, f, fs)})), +t: {Ss.Tail.call(Fl.State{k, e, ks}) == Some{d0} : MC()}) ->
  ({L.Step.is_next(Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs})))) == True{} : Bool} &
    {Fl.State.run(1n+i, bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs}))) == Ss.Call.step(bs, L.Call.over(d0, Con{g, gs})) : Fl.Step}):
  +sf = {starts.at(bs, c, starts(bs, c), f, fs) : {Ss.Call.step(bs, L.Call.over(c, Con{f, fs})) == Ex.Out.step(bs, starts.out(bs, c, starts(bs, c)), f, fs) : Fl.Step}}
  +sg = {starts.at(bs, c, starts(bs, c), g, gs) : {Ss.Call.step(bs, L.Call.over(c, Con{g, gs})) == Ex.Out.step(bs, starts.out(bs, c, starts(bs, c)), g, gs) : Fl.Step}}
  +r = {(%Equal.sym(Fl.Step, Ss.Call.step(bs, L.Call.over(c, Con{g, gs})), Ex.Out.step(bs, starts.out(bs, c, starts(bs, c)), g, gs), sg) : {Fl.State.run(i, bs, _) == P.At(k, e, ks, Con{g, gs}) : Fl.Step};
    all(i, bs, starts.out(bs, c, starts(bs, c)), k, e, ks, f, fs, (%sf : Ss.Above(i, bs, _, Con{f, fs}); a), (%sf : {Fl.State.run(i, bs, _) == P.At(k, e, ks, Con{f, fs}) : Fl.Step}; q), g, gs)) :
    {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs}))) == P.At(k, e, ks, Con{g, gs}) : Fl.Step}}
  +fg = {Equal.trans(Bool, Fl.State.is_fine(Fl.State{k, e, Ex.Below(ks, g, gs)}), Fl.State.is_fine(Fl.State{k, e, Ex.Below(ks, f, fs)}), True{}, fine.all(k, e, ks, f, fs, g, gs), fine) : A.T(Fl.State.is_fine(Fl.State{k, e, Ex.Below(ks, g, gs)}))}
  +tg = {Equal.trans(MC(), Ss.Tail.call(Fl.State{k, e, Ex.Below(ks, g, gs)}), Over(Ss.Tail.call(Fl.State{k, e, ks}), Con{g, gs}), Some{L.Call.over(d0, Con{g, gs})}, tail.over(k, e, ks, Con{g, gs}),
    Equal.cong(MC(), MC(), z => Over(z, Con{g, gs}), Ss.Tail.call(Fl.State{k, e, ks}), Some{d0}, t)) : {Ss.Tail.call(Fl.State{k, e, Ex.Below(ks, g, gs)}) == Some{L.Call.over(d0, Con{g, gs})} : MC()}}
  ((%Equal.sym(Fl.Step, Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs}))), P.At(k, e, ks, Con{g, gs}), r) : {L.Step.is_next(_) == True{} : Bool}; {==}),
    Equal.trans(Fl.Step, Fl.State.run(1n+i, bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs}))), Fl.State.step(bs, Fl.State{k, e, Ex.Below(ks, g, gs)}), Ss.Call.step(bs, L.Call.over(d0, Con{g, gs})),
      P.next.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs})), k, e, Ex.Below(ks, g, gs), r),
      Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{k, e, Ex.Below(ks, g, gs)}), Fl.State.step.of(bs, Fl.State{k, e, Ex.Below(ks, g, gs)}), Ss.Call.step(bs, L.Call.over(d0, Con{g, gs})),
        fine.step(bs, Fl.State{k, e, Ex.Below(ks, g, gs)}, fg),
        makes.at(bs, Ss.Tail.call(Fl.State{k, e, Ex.Below(ks, g, gs)}), L.Call.over(d0, Con{g, gs}), Fl.State.step.of(bs, Fl.State{k, e, Ex.Below(ks, g, gs)}), tg, tail.makes(k, e, Ex.Below(ks, g, gs), bs)))))

def goes(+bs: P.Bls(), +i: Nat, +c: Ss.Call, +d0: Ss.Call, +f: Fl.Frame, +fs: P.Fs(), +k: Fl.Code, +e: Fl.Val, +ks: P.Fs(), hs: P.Fs(), n: {L.Frames.is_none(hs) == False{} : Bool},
  +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})), Con{f, fs}), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == P.At(k, e, ks, Con{f, fs}) : Fl.Step},
  +fine: A.T(Fl.State.is_fine(Fl.State{k, e, Ex.Below(ks, f, fs)})), +t: {Ss.Tail.call(Fl.State{k, e, ks}) == Some{d0} : MC()}) ->
  ({L.Step.is_next(Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, hs)))) == True{} : Bool} &
    {Fl.State.run(1n+i, bs, Ss.Call.step(bs, L.Call.over(c, hs))) == Ss.Call.step(bs, L.Call.over(d0, hs)) : Fl.Step}):
  match hs:
    case Nil{}:
      K.ft({L.Step.is_next(Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Nil{})))) == True{} : Bool} &
        {Fl.State.run(1n+i, bs, Ss.Call.step(bs, L.Call.over(c, Nil{}))) == Ss.Call.step(bs, L.Call.over(d0, Nil{})) : Fl.Step}, n)
    case Con{+g, +gs}:
      goes.at(bs, i, c, d0, f, fs, k, e, ks, g, gs, a, q, fine, t)

def hop.of(m: MC(), +bs: P.Bls(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +f: Fl.Frame, +fs: P.Fs(), +k: Fl.Code, +e: Fl.Val, +ks: P.Fs(), +em: {Ss.Tail.call(Fl.State{k, e, ks}) == m : MC()}, +o: {Over(m, Con{f, fs}) == Some{d} : MC()},
  +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})), Con{f, fs}), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == P.At(k, e, ks, Con{f, fs}) : Fl.Step},
  +fine: A.T(Fl.State.is_fine(Fl.State{k, e, Ex.Below(ks, f, fs)}))) -> Hop(bs, i, c, d, Con{f, fs}):
  match m:
    case Some{+d0}:
      (d0, (Equal.sym(Ss.Call, L.Call.over(d0, Con{f, fs}), d, K.some.inj(Ss.Call, L.Call.over(d0, Con{f, fs}), d, o)), +hs => n => goes(bs, i, c, d0, f, fs, k, e, ks, hs, n, a, q, fine, em)))
    case None{}:
      K.ft(Hop(bs, i, c, d, Con{f, fs}), Equal.cong(MC(), Bool, z => is_none(z), None{}, Some{d}, o))

def hop.above(+bs: P.Bls(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +f: Fl.Frame, +fs: P.Fs(), +k: Fl.Code, +e: Fl.Val, +hs: P.Fs(),
  +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})), Con{f, fs}), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == Fl.Step.next{Fl.State{k, e, hs}} : Fl.Step},
  +fine: A.T(Fl.State.is_fine(Fl.State{k, e, hs})), +t: {Ss.Tail.call(Fl.State{k, e, hs}) == Some{d} : MC()}, w: P.Over(hs, Con{f, fs})) -> Hop(bs, i, c, d, Con{f, fs}):
  (+ks, +o) = w
  hop.of(Ss.Tail.call(Fl.State{k, e, ks}), bs, i, c, d, f, fs, k, e, ks, {==},
    Equal.trans(MC(), Over(Ss.Tail.call(Fl.State{k, e, ks}), Con{f, fs}), Ss.Tail.call(Fl.State{k, e, P.On(ks, Con{f, fs})}), Some{d}, Equal.sym(MC(), Ss.Tail.call(Fl.State{k, e, P.On(ks, Con{f, fs})}), Over(Ss.Tail.call(Fl.State{k, e, ks}), Con{f, fs}), tail.over(k, e, ks, Con{f, fs})),
      (%o : {Ss.Tail.call(Fl.State{k, e, _}) == Some{d} : MC()}; t)),
    a, (%o : {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == Fl.Step.next{Fl.State{k, e, _}} : Fl.Step}; q), (%o : A.T(Fl.State.is_fine(Fl.State{k, e, _})); fine))

# Flow comes from the call c to the state s, stays above the frames f and fs, and s makes the call d. Then it does so on all frames
def hop(+bs: P.Bls(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +f: Fl.Frame, +fs: P.Fs(), +k: Fl.Code, +e: Fl.Val, +hs: P.Fs(),
  +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})), Con{f, fs}), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == Fl.Step.next{Fl.State{k, e, hs}} : Fl.Step},
  +fine: A.T(Fl.State.is_fine(Fl.State{k, e, hs})), +t: {Ss.Tail.call(Fl.State{k, e, hs}) == Some{d} : MC()}) -> Hop(bs, i, c, d, Con{f, fs}):
  hop.above(bs, i, c, d, f, fs, k, e, hs, a, q, fine, t, P.above.frames(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})), k, e, hs, Con{f, fs}, q, a))
