# A run that goes on does the same with more frames below
# ========================================================
#
# exits.bend compares two runs that both have a frame below them. Here the first run can have none: it ends where the second one gives its value to a
# frame. FACT run: the run of a state comes to a state after n steps. With the frames fs below, it comes to the same state, with fs below.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as V
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./acts.bend as Ac
import ./exits.bend as Ex
import ./walk.bend as Wa
import ./one.bend as Oc

def Bls() -> Data:
  List<&2, Fl.Block>

def Fs() -> Data:
  List<&2, Fl.Frame>

def On(js: Fs(), fs: Fs()) -> Fs():
  List.append(&2, Fl.Frame, js, fs)

# the step s with the frames fs below
def Over(+bs: Bls(), s: Fl.Step, fs: Fs()) -> Fl.Step:
  match s:
    case Fl.Step.next{Fl.State{c, e, js}}:
      Fl.Step.next{Fl.State{c, e, On(js, fs)}}
    case Fl.Step.done{v}:
      Fl.Step.ret(bs, v, fs)
    case Fl.Step.stuck{}:
      Fl.Step.stuck{}
    case Fl.Step.wrong{}:
      Fl.Step.wrong{}

def Adds(+bs: Bls(), +js: Fs(), +fs: Fs(), -k: Fs() -> Fl.Step) -> Data:
  {k(On(js, fs)) == Over(bs, k(js), fs) : Fl.Step}

# The end of a block
# ------------------

def start(b: Bool, +bs: Bls(), +js: Fs(), +fs: Fs(), +c: Fl.Code, +e: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.start(b, c, e, z)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def enter(b: Maybe<&2, Fl.Block>, +bs: Bls(), +js: Fs(), +fs: Fs(), +w: Fl.Way, +vs: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.enter(b, w, vs, z)):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), bs, js, fs, c, vs)
    case None{}:
      {==}

def ret(+bs: Bls(), js: Fs(), +fs: Fs(), +v: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.ret(bs, v, z)):
  match js:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+g, +vs}, +rest}:
      enter(Fl.Block.find(bs, g), bs, rest, fs, Fl.Way.frame{}, Fl.Val.con{v, vs})

def pair(b: Bool, +bs: Bls(), +js: Fs(), +fs: Fs(), +q: Bk.Quan, +x: Fl.Val, +y: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.eval.pair(b, q, x, y, z)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def two(t: Maybe<&2, Fl.Two>, +bs: Bls(), +js: Fs(), +fs: Fs(), +v: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.eval.two(bs, t, v, z)):
  match t:
    case Some{Fl.Two{+q, +x, +y}}:
      pair(Cd.Quan.is_dead(q), bs, js, fs, q, x, y)
    case None{}:
      ret(bs, js, fs, v)

def eval(b: Bool, +bs: Bls(), +js: Fs(), +fs: Fs(), +v: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.eval.if(b, bs, v, z)):
  match b:
    case True{}:
      ret(bs, js, fs, v)
    case False{}:
      V.val.at.f(10n, Fs() -> Fl.Step, v, u => z => Fl.Step.eval.if(False{}, bs, u, z), u => z => Fl.Step.eval.two(bs, Fl.Val.two(u), u, z), _ => r => Adds(bs, js, fs, r),
        u => two(Fl.Val.two(u), bs, js, fs, u), {==}, g => vs => enter(Fl.Block.find(bs, g), bs, js, fs, Fl.Way.exp{}, vs))

def app.if(b: Bool, ok: Bool, +bs: Bls(), +js: Fs(), +fs: Fs(), +c: Fl.Code, +vs: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.app.if(b, ok, c, vs, z)):
  match b:
    case True{}:
      start(ok, bs, js, fs, c, vs)
    case False{}:
      {==}

def app.enter(b: Maybe<&2, Fl.Block>, +bs: Bls(), +js: Fs(), +fs: Fs(), +d: Bool, +vs: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.app.enter(b, d, vs, z)):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), bs, js, fs, c, vs)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      {==}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      {==}
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      {==}
    case None{}:
      {==}

def app(+bs: Bls(), +js: Fs(), +fs: Fs(), +d: Bool, f: Fl.Val, +x: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.app(bs, d, f, x, z)):
  V.val.at.f(9n, Fs() -> Fl.Step, f, u => z => Fl.Step.app(bs, d, u, x, z), _ => z => Fl.Step.stuck{}, _ => r => Adds(bs, js, fs, r), _ => {==}, {==},
    g => vs => app.enter(Fl.Block.find(bs, g), bs, js, fs, d, Fl.Val.con{x, vs}))

def rest(xs: Fl.Val, +js: Fs(), +fs: Fs(), +t: Bool) -> {Fl.Step.apply.rest(t, xs, On(js, fs)) == On(Fl.Step.apply.rest(t, xs, js), fs) : Fs()}:
  V.val.at.f(11n, Fs() -> Fs(), xs, u => z => Fl.Step.apply.rest(t, u, z), u => z => Con{Fl.Frame{Fl.Rt.apply(t), A.One(u)}, z}, _ => r => {r(On(js, fs)) == On(r(js), fs) : Fs()},
    u => {==}, {==}, {==})

def apply.if(dead: Bool, t: Bool, +bs: Bls(), +js: Fs(), +fs: Fs(), +f: Fl.Val, +x: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.apply.if(dead, t, bs, f, x, z)):
  match dead t:
    case True{} True{}:
      app(bs, js, fs, True{}, f, x)
    case True{} False{}:
      app(bs, js, fs, True{}, f, x)
    case False{} False{}:
      app(bs, js, fs, False{}, f, x)
    case False{} True{}:
      {==}

def apply.on(+d: Bool, +t: Bool, +bs: Bls(), +js: Fs(), +fs: Fs(), +f: Fl.Val, +x: Fl.Val, +xs: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.apply.if(d, t, bs, f, x, Fl.Step.apply.rest(t, xs, z))):
  %Equal.sym(Fs(), Fl.Step.apply.rest(t, xs, On(js, fs)), On(Fl.Step.apply.rest(t, xs, js), fs), rest(xs, js, fs, t)) :
    {Fl.Step.apply.if(d, t, bs, f, x, _) == Over(bs, Fl.Step.apply.if(d, t, bs, f, x, Fl.Step.apply.rest(t, xs, js)), fs) : Fl.Step}
  apply.if(d, t, bs, Fl.Step.apply.rest(t, xs, js), fs, f, x)

def apply(+bs: Bls(), +js: Fs(), +fs: Fs(), +t: Bool, +f: Fl.Val, xs: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.apply(bs, t, f, xs, z)):
  V.val.at.f2(11n, 12n, Fs() -> Fl.Step, xs, u => z => Fl.Step.apply(bs, t, f, u, z), _ => z => Fl.Step.wrong{}, _ => r => Adds(bs, js, fs, r), _ => {==}, {==},
    ret(bs, js, fs, f),
    a => b => V.val.at.f(0n, Fs() -> Fl.Step, a, u => z => Fl.Step.apply(bs, t, f, Fl.Val.con{u, b}, z), _ => z => Fl.Step.wrong{}, _ => r => Adds(bs, js, fs, r), _ => {==}, {==},
      q => V.val.at.f(12n, Fs() -> Fl.Step, b, u => z => Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, u}, z), _ => z => Fl.Step.wrong{}, _ => r => Adds(bs, js, fs, r), _ => {==}, {==},
        x => xs2 => apply.on(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, js, fs, f, x, xs2))))

def meet(i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>, +bs: Bls(), +js: Fs(), +fs: Fs()) -> Adds(bs, js, fs, z => Fl.Step.min.of(El.Eval.meet.of(i, j), bs, z)):
  match i j:
    case Some{+p} Some{+q}:
      ret(bs, js, fs, Fl.Val.lab{El.Quan.name(El.Quan.min(p, q))})
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def min(+bs: Bls(), +js: Fs(), +fs: Fs(), a: Fl.Val, +b: Fl.Val) -> Adds(bs, js, fs, z => Fl.Step.min(a, b, bs, z)):
  V.val.at.f(0n, Fs() -> Fl.Step, a, u => z => Fl.Step.min(u, b, bs, z), _ => z => Fl.Step.stuck{}, _ => r => Adds(bs, js, fs, r), _ => {==}, {==},
    i => V.val.at.f(0n, Fs() -> Fl.Step, b, u => z => Fl.Step.min(Fl.Val.lab{i}, u, bs, z), _ => z => Fl.Step.stuck{}, _ => r => Adds(bs, js, fs, r), _ => {==}, {==},
      j => meet(El.Quan.read(i), El.Quan.read(j), bs, js, fs)))

# One step
# --------

def with(m: A.MV(), +bs: Bls(), +js: Fs(), +fs: Fs(), -k: Fl.Val -> Fs() -> Fl.Step, h: @+v: Fl.Val -> Adds(bs, js, fs, k(v))) -> Adds(bs, js, fs, z => Fl.Step.with(m, v => k(v, z))):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      {==}

def with2(m: A.MV(), n: A.MV(), +bs: Bls(), +js: Fs(), +fs: Fs(), -k: Fl.Val -> Fl.Val -> Fs() -> Fl.Step, h: @+v: Fl.Val -> @+w: Fl.Val -> Adds(bs, js, fs, k(v, w))) -> Adds(bs, js, fs, z => Fl.Step.with2(m, n, v => w => k(v, w, z))):
  match m n:
    case Some{+v} Some{+w}:
      h(v, w)
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def gate(b: Bool, +bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +fs: Fs(), h: Adds(bs, js, fs, z => Fl.State.step.of(bs, Fl.State{c, e, z}))) -> {Fl.State.step.if(b, bs, Fl.State{c, e, On(js, fs)}) == Over(bs, Fl.State.step.if(b, bs, Fl.State{c, e, js}), fs) : Fl.Step}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def Next(+bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +fs: Fs(), +u: Fl.State) -> Data:
  {Fl.State.step(bs, Fl.State{c, e, On(js, fs)}) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}

def next.of(+bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +fs: Fs(), +u: Fl.State, h: Adds(bs, js, fs, z => Fl.State.step(bs, Fl.State{c, e, z})), q: {Fl.State.step(bs, Fl.State{c, e, js}) == Fl.Step.next{u} : Fl.Step}) -> Next(bs, c, e, js, fs, u):
  %q : {Fl.State.step(bs, Fl.State{c, e, On(js, fs)}) == Over(bs, _, fs) : Fl.Step}
  h

def is_next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

def not.next(-G: Type, +s: Fl.Step, +u: Fl.State, h: {is_next(s) == False{} : Bool}, q: {s == Fl.Step.next{u} : Fl.Step}) -> G:
  K.ft(G, (%q : {is_next(_) == False{} : Bool}; h))

# a value that goes to no frame ends the run
def last(b: Bool, m: A.MV(), +bs: Bls()) -> {is_next(Ac.Gate(b, Fl.Step.with(m, v => Fl.Step.ret(bs, v, Nil{})))) == False{} : Bool}:
  match b m:
    case True{} Some{_}:
      {==}
    case True{} None{}:
      {==}
    case False{} Some{_}:
      {==}
    case False{} None{}:
      {==}

def ret.next(js: Fs(), +bs: Bls(), +a: Fl.Atom, +e: Fl.Val, +fs: Fs(), +u: Fl.State, q: {Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, js}) == Fl.Step.next{u} : Fl.Step}) -> Next(bs, Fl.Code.ret{a}, e, js, fs, u):
  match js:
    case Nil{}:
      not.next(Next(bs, Fl.Code.ret{a}, e, Nil{}, fs, u), Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, Nil{}}), u,
        (%Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, Nil{}}), Ac.Gate(Fl.Atom.is_term(e, a), Fl.Step.with(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, Nil{}))), Ac.step.gate(bs, Fl.State{Fl.Code.ret{a}, e, Nil{}})) : {is_next(_) == False{} : Bool};
          last(Fl.Atom.is_term(e, a), Fl.Atom.val(e, a), bs)), q)
    case Con{+f, +more}:
      next.of(bs, Fl.Code.ret{a}, e, Con{f, more}, fs, u, with(Fl.Atom.val(e, a), bs, Con{f, more}, fs, v => z => Fl.Step.ret(bs, v, z), +v => ret(bs, Con{f, more}, fs, v)), q)

def act(o: Ac.Act, +bs: Bls(), +e: Fl.Val, +js: Fs(), +fs: Fs()) -> {Ac.Act.step(o, e, On(js, fs)) == Over(bs, Ac.Act.step(o, e, js), fs) : Fl.Step}:
  match o:
    case Ac.Act.stay{_}:
      {==}
    case Ac.Act.bind{_, _}:
      {==}
    case Ac.Act.stuck{}:
      {==}
    case Ac.Act.wrong{}:
      {==}

def inner.two(+bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +fs: Fs(), +o: Ac.Act, a: {Fl.State.step(bs, Fl.State{c, e, On(js, fs)}) == Ac.Act.step(o, e, On(js, fs)) : Fl.Step}, b: {Fl.State.step(bs, Fl.State{c, e, js}) == Ac.Act.step(o, e, js) : Fl.Step}) -> Adds(bs, js, fs, z => Fl.State.step(bs, Fl.State{c, e, z})):
  Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{c, e, On(js, fs)}), Ac.Act.step(o, e, On(js, fs)), Over(bs, Fl.State.step(bs, Fl.State{c, e, js}), fs), a,
    Equal.trans(Fl.Step, Ac.Act.step(o, e, On(js, fs)), Over(bs, Ac.Act.step(o, e, js), fs), Over(bs, Fl.State.step(bs, Fl.State{c, e, js}), fs), act(o, bs, e, js, fs),
      Equal.cong(Fl.Step, Fl.Step, z => Over(bs, z, fs), Ac.Act.step(o, e, js), Fl.State.step(bs, Fl.State{c, e, js}), Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, js}), Ac.Act.step(o, e, js), b))))

def inner(+bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +fs: Fs(), +t: A.T(Ac.Head(c, Nil{}))) -> Adds(bs, js, fs, z => Fl.State.step(bs, Fl.State{c, e, z})):
  +o = Wa.Does(bs, c, Nil{}, e, t)
  inner.two(bs, c, e, js, fs, o, Wa.does(bs, c, Nil{}, e, t, o, {==}, e, A.same.refl(Nil{}, e), On(js, fs)), Wa.does(bs, c, Nil{}, e, t, o, {==}, e, A.same.refl(Nil{}, e), js))

# a value that goes to no frame ends the run, and it must be a term
def Goes(c: Fl.Code, js: Fs()) -> Data:
  match c js:
    case Fl.Code.ret{_} Nil{}:
      Empty
    case _ _:
      Unit

def adds.ret(js: Fs(), +bs: Bls(), +a: Fl.Atom, +e: Fl.Val, +fs: Fs(), o: Goes(Fl.Code.ret{a}, js)) -> Adds(bs, js, fs, z => Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, z})):
  match js:
    case Nil{}:
      Empty.absurd(Adds(bs, Nil{}, fs, z => Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, z})), o)
    case Con{+f, +more}:
      with(Fl.Atom.val(e, a), bs, Con{f, more}, fs, v => z => Fl.Step.ret(bs, v, z), +v => ret(bs, Con{f, more}, fs, v))

# FACT: one step is the same with more frames below
def adds(c: Fl.Code, +bs: Bls(), +e: Fl.Val, +js: Fs(), +fs: Fs(), o: Goes(c, js)) -> Adds(bs, js, fs, z => Fl.State.step(bs, Fl.State{c, e, z})):
  match c:
    case Fl.Code.op{+o, +d}:
      inner(bs, Fl.Code.op{o, d}, e, js, fs, Oc.op.nil(o))
    case Fl.Code.open{+a, +d}:
      inner(bs, Fl.Code.open{a, d}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.split{+z, +a, +d}:
      inner(bs, Fl.Code.split{z, a, d}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.unpair{+a, +d}:
      inner(bs, Fl.Code.unpair{a, d}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.pair{+z, +a, +d}:
      inner(bs, Fl.Code.pair{z, a, d}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.data{+a, +d}:
      inner(bs, Fl.Code.data{a, d}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.rfl{+a, +d}:
      inner(bs, Fl.Code.rfl{a, d}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.mat{+a, +k, +h, +m}:
      inner(bs, Fl.Code.mat{a, k, h, m}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.norm{+a, +d}:
      inner(bs, Fl.Code.norm{a, d}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      inner(bs, Fl.Code.arm{a, k, n, h, o, m}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.more{+a, +h, +m}:
      inner(bs, Fl.Code.more{a, h, m}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.num{+z, +a, +h, +m}:
      inner(bs, Fl.Code.num{z, a, h, m}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.len{+a, +h, +m}:
      inner(bs, Fl.Code.len{a, h, m}, e, js, fs, Oc.atom.nil(a))
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      inner(bs, Fl.Code.test{z, a, b, h, m}, e, js, fs, K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(b, Nil{}), Oc.atom.nil(a), Oc.atom.nil(b)))
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      inner(bs, Fl.Code.at{a, k, i, h, m}, e, js, fs, K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}), Nc.Atom.is_there(i, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(k, Nil{}), Oc.atom.nil(a), Oc.atom.nil(k)), Oc.atom.nil(i)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      inner(bs, Fl.Code.put{a, k, i, x, h, m}, e, js, fs, K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}) && Nc.Atom.is_there(i, Nil{}), Nc.Atom.is_there(x, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}), Nc.Atom.is_there(i, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(k, Nil{}), Oc.atom.nil(a), Oc.atom.nil(k)), Oc.atom.nil(i)), Oc.atom.nil(x)))
    case Fl.Code.push{+f, +as, +d}:
      with(Fl.Atom.vals(e, as), bs, js, fs, vs => z => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, z}}}, +vs => {==})
    case Fl.Code.eval{+a}:
      gate(Fl.Atom.is_term(e, a), bs, Fl.Code.eval{a}, e, js, fs, with(Fl.Atom.val(e, a), bs, js, fs, v => z => Fl.Step.eval(bs, v, z), +v => eval(Fl.Val.is_data(v), bs, js, fs, v)))
    case Fl.Code.app{+d, +a, +b}:
      gate(Fl.Atom.is_term(e, a), bs, Fl.Code.app{d, a, b}, e, js, fs, with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, js, fs, v => w => z => Fl.Step.app(bs, d, v, w, z), +v => +w => app(bs, js, fs, d, v, w)))
    case Fl.Code.apply{+d, +a, +b}:
      gate(Fl.Atom.is_term(e, a), bs, Fl.Code.apply{d, a, b}, e, js, fs, with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, js, fs, v => w => z => Fl.Step.apply(bs, d, v, w, z), +v => +w => apply(bs, js, fs, d, v, w)))
    case Fl.Code.jump{+f, +as}:
      gate(True{}, bs, Fl.Code.jump{f, as}, e, js, fs, with(Fl.Atom.vals(e, as), bs, js, fs, vs => z => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, z), +vs => enter(Fl.Block.find(bs, f), bs, js, fs, Fl.Way.run{}, vs)))
    case Fl.Code.min{+a, +b}:
      gate(Fl.Atom.is_term(e, a) && Fl.Atom.is_term(e, b), bs, Fl.Code.min{a, b}, e, js, fs, with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, js, fs, v => w => z => Fl.Step.min(v, w, bs, z), +v => +w => min(bs, js, fs, v, w)))
    case Fl.Code.stuck{}:
      gate(True{}, bs, Fl.Code.stuck{}, e, js, fs, {==})
    case Fl.Code.ret{+a}:
      adds.ret(js, bs, a, e, fs, o)

def next(c: Fl.Code, +bs: Bls(), +e: Fl.Val, +js: Fs(), +fs: Fs(), +u: Fl.State, +q: {Fl.State.step(bs, Fl.State{c, e, js}) == Fl.Step.next{u} : Fl.Step}) -> Next(bs, c, e, js, fs, u):
  match c:
    case Fl.Code.op{+o, +d}:
      next.of(bs, Fl.Code.op{o, d}, e, js, fs, u, adds(Fl.Code.op{o, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.open{+a, +d}:
      next.of(bs, Fl.Code.open{a, d}, e, js, fs, u, adds(Fl.Code.open{a, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.split{+z, +a, +d}:
      next.of(bs, Fl.Code.split{z, a, d}, e, js, fs, u, adds(Fl.Code.split{z, a, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.unpair{+a, +d}:
      next.of(bs, Fl.Code.unpair{a, d}, e, js, fs, u, adds(Fl.Code.unpair{a, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.pair{+z, +a, +d}:
      next.of(bs, Fl.Code.pair{z, a, d}, e, js, fs, u, adds(Fl.Code.pair{z, a, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.data{+a, +d}:
      next.of(bs, Fl.Code.data{a, d}, e, js, fs, u, adds(Fl.Code.data{a, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.rfl{+a, +d}:
      next.of(bs, Fl.Code.rfl{a, d}, e, js, fs, u, adds(Fl.Code.rfl{a, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.mat{+a, +k, +h, +m}:
      next.of(bs, Fl.Code.mat{a, k, h, m}, e, js, fs, u, adds(Fl.Code.mat{a, k, h, m}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.norm{+a, +d}:
      next.of(bs, Fl.Code.norm{a, d}, e, js, fs, u, adds(Fl.Code.norm{a, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      next.of(bs, Fl.Code.arm{a, k, n, h, o, m}, e, js, fs, u, adds(Fl.Code.arm{a, k, n, h, o, m}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.more{+a, +h, +m}:
      next.of(bs, Fl.Code.more{a, h, m}, e, js, fs, u, adds(Fl.Code.more{a, h, m}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.num{+z, +a, +h, +m}:
      next.of(bs, Fl.Code.num{z, a, h, m}, e, js, fs, u, adds(Fl.Code.num{z, a, h, m}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.len{+a, +h, +m}:
      next.of(bs, Fl.Code.len{a, h, m}, e, js, fs, u, adds(Fl.Code.len{a, h, m}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      next.of(bs, Fl.Code.test{z, a, b, h, m}, e, js, fs, u, adds(Fl.Code.test{z, a, b, h, m}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      next.of(bs, Fl.Code.at{a, k, i, h, m}, e, js, fs, u, adds(Fl.Code.at{a, k, i, h, m}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      next.of(bs, Fl.Code.put{a, k, i, x, h, m}, e, js, fs, u, adds(Fl.Code.put{a, k, i, x, h, m}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.push{+f, +as, +d}:
      next.of(bs, Fl.Code.push{f, as, d}, e, js, fs, u, adds(Fl.Code.push{f, as, d}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.eval{+a}:
      next.of(bs, Fl.Code.eval{a}, e, js, fs, u, adds(Fl.Code.eval{a}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.app{+d, +a, +b}:
      next.of(bs, Fl.Code.app{d, a, b}, e, js, fs, u, adds(Fl.Code.app{d, a, b}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.apply{+d, +a, +b}:
      next.of(bs, Fl.Code.apply{d, a, b}, e, js, fs, u, adds(Fl.Code.apply{d, a, b}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.jump{+f, +as}:
      next.of(bs, Fl.Code.jump{f, as}, e, js, fs, u, adds(Fl.Code.jump{f, as}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.min{+a, +b}:
      next.of(bs, Fl.Code.min{a, b}, e, js, fs, u, adds(Fl.Code.min{a, b}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.stuck{}:
      next.of(bs, Fl.Code.stuck{}, e, js, fs, u, adds(Fl.Code.stuck{}, bs, e, js, fs, Unit{}), q)
    case Fl.Code.ret{+a}:
      ret.next(js, bs, a, e, fs, u, q)

# A run
# -----

def stays.done(m: Nat, +bs: Bls(), +v: Fl.Val) -> {is_next(Fl.State.run(m, bs, Fl.Step.done{v})) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def stays.stuck(m: Nat, +bs: Bls()) -> {is_next(Fl.State.run(m, bs, Fl.Step.stuck{})) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def stays.wrong(m: Nat, +bs: Bls()) -> {is_next(Fl.State.run(m, bs, Fl.Step.wrong{})) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def step.run(+m: Nat, +bs: Bls(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +fs: Fs(), +u: Fl.State, s: Fl.Step, +qs: {Fl.State.step(bs, Fl.State{c, e, js}) == s : Fl.Step}, h: {Fl.State.run(m, bs, s) == Fl.Step.next{u} : Fl.Step},
  ih: @+v: Fl.State -> {Fl.State.run(m, bs, Fl.Step.next{v}) == Fl.Step.next{u} : Fl.Step} -> {Fl.State.run(m, bs, Over(bs, Fl.Step.next{v}, fs)) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}) ->
  {Fl.State.run(m, bs, Fl.State.step(bs, Fl.State{c, e, On(js, fs)})) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}:
  match s:
    case Fl.Step.next{+v}:
      %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, On(js, fs)}), Over(bs, Fl.Step.next{v}, fs), next(c, bs, e, js, fs, v, qs)) : {Fl.State.run(m, bs, _) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}
      ih(v)(h)
    case Fl.Step.done{+v}:
      not.next({Fl.State.run(m, bs, Fl.State.step(bs, Fl.State{c, e, On(js, fs)})) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}, Fl.State.run(m, bs, Fl.Step.done{v}), u, stays.done(m, bs, v), h)
    case Fl.Step.stuck{}:
      not.next({Fl.State.run(m, bs, Fl.State.step(bs, Fl.State{c, e, On(js, fs)})) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}, Fl.State.run(m, bs, Fl.Step.stuck{}), u, stays.stuck(m, bs), h)
    case Fl.Step.wrong{}:
      not.next({Fl.State.run(m, bs, Fl.State.step(bs, Fl.State{c, e, On(js, fs)})) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}, Fl.State.run(m, bs, Fl.Step.wrong{}), u, stays.wrong(m, bs), h)

def run.next(n: Nat, +bs: Bls(), s: Fl.State, +fs: Fs(), +u: Fl.State, h: {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.next{u} : Fl.Step}) -> {Fl.State.run(n, bs, Over(bs, Fl.Step.next{s}, fs)) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}:
  match n s:
    case 0n Fl.State{+c, +e, +js}:
      Equal.cong(Fl.Step, Fl.Step, z => Over(bs, z, fs), Fl.Step.next{Fl.State{c, e, js}}, Fl.Step.next{u}, h)
    case 1n+(+m) Fl.State{+c, +e, +js}:
      step.run(m, bs, c, e, js, fs, u, Fl.State.step(bs, Fl.State{c, e, js}), {==}, h, +v => g => run.next(m, bs, v, fs, u, g))

# FACT
def run(+n: Nat, +bs: Bls(), s: Fl.Step, +fs: Fs(), +u: Fl.State, h: {Fl.State.run(n, bs, s) == Fl.Step.next{u} : Fl.Step}) -> {Fl.State.run(n, bs, Over(bs, s, fs)) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}:
  match s:
    case Fl.Step.next{+v}:
      run.next(n, bs, v, fs, u, h)
    case Fl.Step.done{+v}:
      not.next({Fl.State.run(n, bs, Fl.Step.ret(bs, v, fs)) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}, Fl.State.run(n, bs, Fl.Step.done{v}), u, stays.done(n, bs, v), h)
    case Fl.Step.stuck{}:
      not.next({Fl.State.run(n, bs, Fl.Step.stuck{}) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}, Fl.State.run(n, bs, Fl.Step.stuck{}), u, stays.stuck(n, bs), h)
    case Fl.Step.wrong{}:
      not.next({Fl.State.run(n, bs, Fl.Step.wrong{}) == Over(bs, Fl.Step.next{u}, fs) : Fl.Step}, Fl.State.run(n, bs, Fl.Step.wrong{}), u, stays.wrong(n, bs), h)
