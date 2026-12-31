# How a call beside ends
# ======================
#
# The call c gives v to the frame T, which gets stuck with each value. FACT found: then v is a term, or the call comes to a state that returns the
# value v of an atom, and nothing is left above the frame. So with any frame g in the place of T, the run comes to the same state above g.
# Other instructions return only terms.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/proofs/view.bend as Vw
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/below.bend as Bl
import ../../../../Compiler/Native/proofs/one.bend as Oc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/calls.bend as Nc
import ./more_run.bend as M
import ./value_flow.bend as V
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# The last value is a term
# ------------------------

def Fin(s: Fl.Step) -> Data:
  match s:
    case Fl.Step.done{v}:
      T(Fl.Val.is_term(v))
    case _:
      Unit

def fin.start(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: Ac.Fs()) -> Fin(Fl.Step.start(ok, c, vs, fs)):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def fin.enter(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: Ac.Fs()) -> Fin(Fl.Step.enter(b, w, vs, fs)):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      fin.start(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs)
    case None{}:
      Unit{}

def fin.ret(fs: Ac.Fs(), +bs: M.Bs(), +v: Fl.Val, h: T(Fl.Val.is_term(v))) -> Fin(Fl.Step.ret(bs, v, fs)):
  match fs:
    case Nil{}:
      h
    case Con{Fl.Frame{+g, +vs}, +rest}:
      fin.enter(Fl.Block.find(bs, g), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest)

def fin.pair(b: Bool, +q: Bk.Quan, +x: Fl.Val, +y: Fl.Val, +fs: Ac.Fs()) -> Fin(Fl.Step.eval.pair(b, q, x, y, fs)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def fin.two(t: Maybe<&2, Fl.Two>, +bs: M.Bs(), +v: Fl.Val, +fs: Ac.Fs(), h: T(Fl.Val.is_term(v))) -> Fin(Fl.Step.eval.two(bs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +x, +y}}:
      fin.pair(Cd.Quan.is_dead(q), q, x, y, fs)
    case None{}:
      fin.ret(fs, bs, v, h)

def fin.eval(b: Bool, +bs: M.Bs(), +v: Fl.Val, +fs: Ac.Fs(), h: T(Fl.Val.is_term(v))) -> Fin(Fl.Step.eval.if(b, bs, v, fs)):
  match b:
    case True{}:
      fin.ret(fs, bs, v, h)
    case False{}:
      Vw.val.at.f(10n, Fl.Step, v, u => Fl.Step.eval.if(False{}, bs, u, fs), u => Fl.Step.eval.two(bs, Fl.Val.two(u), u, fs), u => r => T(Fl.Val.is_term(u)) -> Fin(r),
        +u => k => fin.two(Fl.Val.two(u), bs, u, fs, k), {==}, +g => +vs => k => fin.enter(Fl.Block.find(bs, g), Fl.Way.exp{}, vs, fs))(h)

def fin.app.if(b: Bool, +ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: Ac.Fs()) -> Fin(Fl.Step.app.if(b, ok, c, vs, fs)):
  match b:
    case True{}:
      fin.start(ok, c, vs, fs)
    case False{}:
      Unit{}

def fin.app.enter(b: Maybe<&2, Fl.Block>, +d: Bool, +vs: Fl.Val, +fs: Ac.Fs()) -> Fin(Fl.Step.app.enter(b, d, vs, fs)):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      fin.app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def fin.app(+bs: M.Bs(), +d: Bool, f: Fl.Val, +x: Fl.Val, +fs: Ac.Fs()) -> Fin(Fl.Step.app(bs, d, f, x, fs)):
  Vw.val.at.f(9n, Fl.Step, f, u => Fl.Step.app(bs, d, u, x, fs), _ => Fl.Step.stuck{}, _ => r => Fin(r), _ => Unit{}, {==}, +g => +vs => fin.app.enter(Fl.Block.find(bs, g), d, Fl.Val.con{x, vs}, fs))

def fin.apply.if(dead: Bool, t: Bool, +bs: M.Bs(), +f: Fl.Val, +x: Fl.Val, +fs: Ac.Fs()) -> Fin(Fl.Step.apply.if(dead, t, bs, f, x, fs)):
  match dead t:
    case True{} True{}:
      fin.app(bs, True{}, f, x, fs)
    case True{} False{}:
      fin.app(bs, True{}, f, x, fs)
    case False{} False{}:
      fin.app(bs, False{}, f, x, fs)
    case False{} True{}:
      Unit{}

def fin.apply(+bs: M.Bs(), +t: Bool, +f: Fl.Val, xs: Fl.Val, +fs: Ac.Fs(), +h: T(Fl.Val.is_term(f))) -> Fin(Fl.Step.apply(bs, t, f, xs, fs)):
  Vw.val.at.f2(11n, 12n, Fl.Step, xs, u => Fl.Step.apply(bs, t, f, u, fs), _ => Fl.Step.wrong{}, _ => r => Fin(r), _ => Unit{}, {==}, fin.ret(fs, bs, f, h),
    a => +b => Vw.val.at.f(0n, Fl.Step, a, u => Fl.Step.apply(bs, t, f, Fl.Val.con{u, b}, fs), _ => Fl.Step.wrong{}, _ => r => Fin(r), _ => Unit{}, {==},
      +q => Vw.val.at.f(12n, Fl.Step, b, u => Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, u}, fs), _ => Fl.Step.wrong{}, _ => r => Fin(r), _ => Unit{}, {==},
        +x => +xs2 => fin.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, Fl.Step.apply.rest(t, xs2, fs)))))

def fin.meet(i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>, +bs: M.Bs(), +fs: Ac.Fs()) -> Fin(Fl.Step.min.of(El.Eval.meet.of(i, j), bs, fs)):
  match i j:
    case Some{+p} Some{+q}:
      fin.ret(fs, bs, Fl.Val.lab{El.Quan.name(El.Quan.min(p, q))}, {==})
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def fin.min(+bs: M.Bs(), a: Fl.Val, +b: Fl.Val, +fs: Ac.Fs()) -> Fin(Fl.Step.min(a, b, bs, fs)):
  Vw.val.at.f(0n, Fl.Step, a, u => Fl.Step.min(u, b, bs, fs), _ => Fl.Step.stuck{}, _ => r => Fin(r), _ => Unit{}, {==},
    +i => Vw.val.at.f(0n, Fl.Step, b, u => Fl.Step.min(Fl.Val.lab{i}, u, bs, fs), _ => Fl.Step.stuck{}, _ => r => Fin(r), _ => Unit{}, {==},
      +j => fin.meet(El.Quan.read(i), El.Quan.read(j), bs, fs)))

def fin.with(m: A.MV(), -f: Fl.Val -> Fl.Step, h: @+v: Fl.Val -> T(Fl.Val.is_term(v)) -> Fin(f(v)), t: T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{})))) -> Fin(Fl.Step.with(m, f)):
  match m:
    case Some{+v}:
      h(v)(t)
    case None{}:
      Unit{}

def fin.with2(m: A.MV(), n: A.MV(), -f: Fl.Val -> Fl.Val -> Fl.Step, h: @+v: Fl.Val -> @+w: Fl.Val -> T(Fl.Val.is_term(v)) -> Fin(f(v, w)), t: T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{})))) -> Fin(Fl.Step.with2(m, n, f)):
  match m n:
    case Some{+v} Some{+w}:
      h(v)(w)(t)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def fin.gate(b: Bool, -s: Fl.Step, h: T(b) -> Fin(s)) -> Fin(Ac.Gate(b, s)):
  match b:
    case True{}:
      h({==})
    case False{}:
      Unit{}

def fin.of(+bs: M.Bs(), +s: Fl.State, h: T(Fl.State.is_fine(s)) -> Fin(Fl.State.step.of(bs, s))) -> Fin(Fl.State.step(bs, s)):
  %Equal.sym(Fl.Step, Fl.State.step(bs, s), Ac.Gate(Fl.State.is_fine(s), Fl.State.step.of(bs, s)), Ac.step.gate(bs, s)) : Fin(_)
  fin.gate(Fl.State.is_fine(s), Fl.State.step.of(bs, s), h)

def fin.act(o: Ac.Act, +e: Fl.Val, +js: Ac.Fs()) -> Fin(Ac.Act.step(o, e, js)):
  match o:
    case Ac.Act.stay{_}:
      Unit{}
    case Ac.Act.bind{_, _}:
      Unit{}
    case Ac.Act.stuck{}:
      Unit{}
    case Ac.Act.wrong{}:
      Unit{}

def fin.inner(+bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +t: A.T(Ac.Head(c, Nil{}))) -> Fin(Fl.State.step(bs, Fl.State{c, e, js})):
  +o = Wa.Does(bs, c, Nil{}, e, t)
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, js}), Ac.Act.step(o, e, js), Wa.does(bs, c, Nil{}, e, t, o, {==}, e, A.same.refl(Nil{}, e), js)) : Fin(_)
  fin.act(o, e, js)

def fin.vals(m: A.MV(), -f: Fl.Val -> Fl.Step, h: @+v: Fl.Val -> Fin(f(v))) -> Fin(Fl.Step.with(m, f)):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      Unit{}

# a value that is returned to no frame must be a term
def fin.back(js: Ac.Fs(), +bs: M.Bs(), +a: Fl.Atom, +e: Fl.Val) -> Fin(Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, js})):
  match js:
    case Nil{}:
      fin.of(bs, Fl.State{Fl.Code.ret{a}, e, Nil{}}, t => fin.with(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, Nil{}), +v => k => k, t))
    case Con{Fl.Frame{+g, +vs}, +rest}:
      fin.vals(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, Con{Fl.Frame{g, vs}, rest}), +v => fin.enter(Fl.Block.find(bs, g), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest))

# FACT: the value that the program ends with is a term
def fin(c: Fl.Code, +bs: M.Bs(), +e: Fl.Val, +js: Ac.Fs()) -> Fin(Fl.State.step(bs, Fl.State{c, e, js})):
  match c:
    case Fl.Code.op{+o, +d}:
      fin.inner(bs, Fl.Code.op{o, d}, e, js, Oc.op.nil(o))
    case Fl.Code.open{+a, +d}:
      fin.inner(bs, Fl.Code.open{a, d}, e, js, Oc.atom.nil(a))
    case Fl.Code.split{+z, +a, +d}:
      fin.inner(bs, Fl.Code.split{z, a, d}, e, js, Oc.atom.nil(a))
    case Fl.Code.unpair{+a, +d}:
      fin.inner(bs, Fl.Code.unpair{a, d}, e, js, Oc.atom.nil(a))
    case Fl.Code.pair{+z, +a, +d}:
      fin.inner(bs, Fl.Code.pair{z, a, d}, e, js, Oc.atom.nil(a))
    case Fl.Code.data{+a, +d}:
      fin.inner(bs, Fl.Code.data{a, d}, e, js, Oc.atom.nil(a))
    case Fl.Code.rfl{+a, +d}:
      fin.inner(bs, Fl.Code.rfl{a, d}, e, js, Oc.atom.nil(a))
    case Fl.Code.mat{+a, +k, +h, +m}:
      fin.inner(bs, Fl.Code.mat{a, k, h, m}, e, js, Oc.atom.nil(a))
    case Fl.Code.norm{+a, +d}:
      fin.inner(bs, Fl.Code.norm{a, d}, e, js, Oc.atom.nil(a))
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      fin.inner(bs, Fl.Code.arm{a, k, n, h, o, m}, e, js, Oc.atom.nil(a))
    case Fl.Code.more{+a, +h, +m}:
      fin.inner(bs, Fl.Code.more{a, h, m}, e, js, Oc.atom.nil(a))
    case Fl.Code.num{+z, +a, +h, +m}:
      fin.inner(bs, Fl.Code.num{z, a, h, m}, e, js, Oc.atom.nil(a))
    case Fl.Code.len{+a, +h, +m}:
      fin.inner(bs, Fl.Code.len{a, h, m}, e, js, Oc.atom.nil(a))
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      fin.inner(bs, Fl.Code.test{z, a, b, h, m}, e, js, K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(b, Nil{}), Oc.atom.nil(a), Oc.atom.nil(b)))
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      fin.inner(bs, Fl.Code.at{a, k, i, h, m}, e, js, K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}), Nc.Atom.is_there(i, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(k, Nil{}), Oc.atom.nil(a), Oc.atom.nil(k)), Oc.atom.nil(i)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      fin.inner(bs, Fl.Code.put{a, k, i, x, h, m}, e, js, K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}) && Nc.Atom.is_there(i, Nil{}), Nc.Atom.is_there(x, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}) && Nc.Atom.is_there(k, Nil{}), Nc.Atom.is_there(i, Nil{}), K.and.i(Nc.Atom.is_there(a, Nil{}), Nc.Atom.is_there(k, Nil{}), Oc.atom.nil(a), Oc.atom.nil(k)), Oc.atom.nil(i)), Oc.atom.nil(x)))
    case Fl.Code.push{+f, +as, +d}:
      fin.vals(Fl.Atom.vals(e, as), vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, js}}}, +vs => Unit{})
    case Fl.Code.ret{+a}:
      fin.back(js, bs, a, e)
    case Fl.Code.eval{+a}:
      fin.of(bs, Fl.State{Fl.Code.eval{a}, e, js}, t => fin.with(Fl.Atom.val(e, a), v => Fl.Step.eval(bs, v, js), +v => k => fin.eval(Fl.Val.is_data(v), bs, v, js, k), t))
    case Fl.Code.app{+d, +a, +b}:
      fin.of(bs, Fl.State{Fl.Code.app{d, a, b}, e, js}, t => fin.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), v => w => Fl.Step.app(bs, d, v, w, js), +v => +w => _ => fin.app(bs, d, v, w, js), t))
    case Fl.Code.apply{+d, +a, +b}:
      fin.of(bs, Fl.State{Fl.Code.apply{d, a, b}, e, js}, t => fin.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), v => w => Fl.Step.apply(bs, d, v, w, js), +v => +w => k => fin.apply(bs, d, v, w, js, k), t))
    case Fl.Code.jump{+f, +as}:
      fin.vals(Fl.Atom.vals(e, as), vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, js), +vs => fin.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, js))
    case Fl.Code.min{+a, +b}:
      fin.of(bs, Fl.State{Fl.Code.min{a, b}, e, js}, t => fin.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), v => w => Fl.Step.min(v, w, bs, js), +v => +w => _ => fin.min(bs, v, w, js), K.and.l(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), t)))
    case Fl.Code.stuck{}:
      Unit{}

# The call above the frame T
# --------------------------

def isnt(-G: Type, -s: Fl.Step, +t: Fl.Step, -f: Fl.Step -> Bool, a: {f(s) == False{} : Bool}, b: T(f(t)), e: {s == t : Fl.Step}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, f(t), False{}, Equal.sym(Bool, f(t), True{}, b), (%e : {f(_) == False{} : Bool}; a)))

def Top(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{Fl.State{_, _, Nil{}}}:
      True{}
    case _:
      False{}

def At(+v: Fl.Val) -> Fl.Step:
  V.At(V.T.code(), V.T.rest(), v)

def Ret(+a: Fl.Atom, +u: Fl.Val, +fs: Ac.Fs()) -> Fl.Step:
  Fl.Step.next{Fl.State{Fl.Code.ret{a}, u, fs}}

# from s, with the frames fs below, the run returns v
def Back(+bs: M.Bs(), +s: Fl.Step, +v: Fl.Val, +fs: Ac.Fs()) -> Data:
  A.Ex(Nat, m => A.Ex(Fl.Atom, a => A.Ex(Fl.Val, u => K.P2({Fl.State.run(m, bs, s) == Ret(a, u, fs) : Fl.Step}, {Fl.Atom.val(u, a) == Some{v} : A.MV()}))))

def Found(+bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs()) -> Data:
  Gc.Alt(T(Fl.Val.is_term(v)), Back(bs, Wa.St(c, e, Bl.On(js, Con{g, fs})), v, Con{g, fs}))

def found.not(-G: Type, m: Nat, +bs: M.Bs(), -s: Fl.Step, +t: Fl.Step, +v: Fl.Val, e: {s == t : Fl.Step}, k: {Fl.State.run(m, bs, t) == t : Fl.Step}, n: {Top(t) == False{} : Bool}, h: V.Eq(Fl.State.run(m, bs, s), At(v))) -> G:
  isnt(G, t, At(v), z => Top(z), n, {==}, Equal.trans(Fl.Step, t, Fl.State.run(m, bs, t), At(v), Equal.sym(Fl.Step, Fl.State.run(m, bs, t), t, k), (%e : V.Eq(Fl.State.run(m, bs, _), At(v)); h)))

def back.up(+bs: M.Bs(), +s: Fl.State, +t: Fl.Step, +v: Fl.Val, +fs: Ac.Fs(), e: {Fl.State.step(bs, s) == t : Fl.Step}, h: Back(bs, t, v, fs)) -> Back(bs, Fl.Step.next{s}, v, fs):
  (+m, (+a, (+u, (r, q)))) = h
  (1n+m, (a, (u, ((%Equal.sym(Fl.Step, Fl.State.step(bs, s), t, e) : {Fl.State.run(m, bs, _) == Ret(a, u, fs) : Fl.Step}; r), q))))

def found.up(+bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +c2: Fl.Code, +e2: Fl.Val, +js2: Ac.Fs(), +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), q: {Fl.State.step(bs, Fl.State{c, e, Bl.On(js, Con{g, fs})}) == Wa.St(c2, e2, Bl.On(js2, Con{g, fs})) : Fl.Step},
  h: Found(bs, c2, e2, js2, v, g, fs)) -> Found(bs, c, e, js, v, g, fs):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{back.up(bs, Fl.State{c, e, Bl.On(js, Con{g, fs})}, Wa.St(c2, e2, Bl.On(js2, Con{g, fs})), v, Con{g, fs}, q, x)}

# a value that T gets is v
def same.at(+m: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +w: Fl.Val, +v: Fl.Val, h: V.Eq(Fl.State.run(m, bs, Fl.Step.ret(bs, w, [V.T()])), At(v))) -> {w == v : Fl.Val}:
  V.at.next(m, bs, V.T.code(), V.T.rest(), w, v, V.t.stops(bs), (%V.t.ends(bs, ha)(w) : V.Eq(Fl.State.run(m, bs, _), At(v)); h))

# no step comes after s
def ends.at(s: Fl.Step, +m: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), +n: {Bl.is_next(s) == False{} : Bool}, f: Fin(s), h: V.Eq(Fl.State.run(m, bs, Bl.Over(bs, s, [V.T()])), At(v))) -> Found(bs, c, e, js, v, g, fs):
  match s:
    case Fl.Step.next{+t}:
      K.ft(Found(bs, c, e, js, v, g, fs), n)
    case Fl.Step.done{+w}:
      Inl{(%same.at(m, bs, ha, w, v, h) : T(Fl.Val.is_term(_)); f)}
    case Fl.Step.stuck{}:
      found.not(Found(bs, c, e, js, v, g, fs), m, bs, Fl.Step.stuck{}, Fl.Step.stuck{}, v, {==}, V.run.stuck(m, bs), {==}, h)
    case Fl.Step.wrong{}:
      found.not(Found(bs, c, e, js, v, g, fs), m, bs, Fl.Step.wrong{}, Fl.Step.wrong{}, v, {==}, Wa.run.wrong(m, bs), {==}, h)

def ret.val(m0: A.MV(), +m: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +a: Fl.Atom, +e: Fl.Val, +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), +q: {Fl.Atom.val(e, a) == m0 : A.MV()}, h: V.Eq(Fl.State.run(m, bs, Fl.Step.with(m0, w => Fl.Step.ret(bs, w, [V.T()]))), At(v))) -> Found(bs, Fl.Code.ret{a}, e, Nil{}, v, g, fs):
  match m0:
    case Some{+w}:
      Inr{{(0n, (a, (e, ({==}, Equal.trans(A.MV(), Fl.Atom.val(e, a), Some{w}, Some{v}, q, Equal.cong(Fl.Val, A.MV(), z => Some{z}, w, v, same.at(m, bs, ha, w, v, h))))))) : Back(bs, Ret(a, e, Con{g, fs}), v, Con{g, fs})}}
    case None{}:
      found.not(Found(bs, Fl.Code.ret{a}, e, Nil{}, v, g, fs), m, bs, Fl.Step.wrong{}, Fl.Step.wrong{}, v, {==}, Wa.run.wrong(m, bs), {==}, h)

def Later(+m: Nat, +bs: M.Bs(), +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs()) -> Type:
  @+c: Fl.Code -> @+e: Fl.Val -> @+js: Ac.Fs() -> V.Eq(Fl.State.run(m, bs, Wa.St(c, e, Bl.On(js, [V.T()]))), At(v)) -> Found(bs, c, e, js, v, g, fs)

def step.found(s: Fl.Step, +m: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), +o: Bl.Goes(c, js), +q: {Fl.State.step(bs, Fl.State{c, e, js}) == s : Fl.Step},
  h: V.Eq(Fl.State.run(m, bs, Fl.State.step(bs, Fl.State{c, e, Bl.On(js, [V.T()])})), At(v)), ih: Later(m, bs, v, g, fs)) -> Found(bs, c, e, js, v, g, fs):
  match s:
    case Fl.Step.next{Fl.State{+c2, +e2, +js2}}:
      found.up(bs, c, e, js, c2, e2, js2, v, g, fs, (%q : {Fl.State.step(bs, Fl.State{c, e, Bl.On(js, Con{g, fs})}) == Bl.Over(bs, _, Con{g, fs}) : Fl.Step}; Bl.adds(c, bs, e, js, Con{g, fs}, o)),
        ih(c2)(e2)(js2)((%q : V.Eq(Fl.State.run(m, bs, Bl.Over(bs, _, [V.T()])), At(v)); (%Bl.adds(c, bs, e, js, [V.T()], o) : V.Eq(Fl.State.run(m, bs, _), At(v)); h))))
    case Fl.Step.done{+w}:
      ends.at(Fl.Step.done{w}, m, bs, ha, c, e, js, v, g, fs, {==}, (%q : Fin(_); fin(c, bs, e, js)), (%q : V.Eq(Fl.State.run(m, bs, Bl.Over(bs, _, [V.T()])), At(v)); (%Bl.adds(c, bs, e, js, [V.T()], o) : V.Eq(Fl.State.run(m, bs, _), At(v)); h)))
    case Fl.Step.stuck{}:
      ends.at(Fl.Step.stuck{}, m, bs, ha, c, e, js, v, g, fs, {==}, (%q : Fin(_); fin(c, bs, e, js)), (%q : V.Eq(Fl.State.run(m, bs, Bl.Over(bs, _, [V.T()])), At(v)); (%Bl.adds(c, bs, e, js, [V.T()], o) : V.Eq(Fl.State.run(m, bs, _), At(v)); h)))
    case Fl.Step.wrong{}:
      ends.at(Fl.Step.wrong{}, m, bs, ha, c, e, js, v, g, fs, {==}, (%q : Fin(_); fin(c, bs, e, js)), (%q : V.Eq(Fl.State.run(m, bs, Bl.Over(bs, _, [V.T()])), At(v)); (%Bl.adds(c, bs, e, js, [V.T()], o) : V.Eq(Fl.State.run(m, bs, _), At(v)); h)))

def ret.found(js: Ac.Fs(), +m: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +a: Fl.Atom, +e: Fl.Val, +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), h: V.Eq(Fl.State.run(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, Bl.On(js, [V.T()])})), At(v)), ih: Later(m, bs, v, g, fs)) -> Found(bs, Fl.Code.ret{a}, e, js, v, g, fs):
  match js:
    case Nil{}:
      ret.val(Fl.Atom.val(e, a), m, bs, ha, a, e, v, g, fs, {==}, h)
    case Con{+f, +rest}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, Con{f, rest}}), m, bs, ha, Fl.Code.ret{a}, e, Con{f, rest}, v, g, fs, Unit{}, {==}, h, ih)

def code.found(c: Fl.Code, +l: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +e: Fl.Val, +js: Ac.Fs(), +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), r: V.Eq(Fl.State.run(l, bs, Fl.State.step(bs, Fl.State{c, e, Bl.On(js, [V.T()])})), At(v)), ih: Later(l, bs, v, g, fs)) -> Found(bs, c, e, js, v, g, fs):
  match c:
    case Fl.Code.op{+o, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), l, bs, ha, Fl.Code.op{o, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.open{+a, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.open{a, d}, e, js}), l, bs, ha, Fl.Code.open{a, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.split{+z, +a, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.split{z, a, d}, e, js}), l, bs, ha, Fl.Code.split{z, a, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.unpair{+a, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, d}, e, js}), l, bs, ha, Fl.Code.unpair{a, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.pair{+z, +a, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.pair{z, a, d}, e, js}), l, bs, ha, Fl.Code.pair{z, a, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.data{+a, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.data{a, d}, e, js}), l, bs, ha, Fl.Code.data{a, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.rfl{+a, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, d}, e, js}), l, bs, ha, Fl.Code.rfl{a, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.mat{+a, +k, +h, +m}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.mat{a, k, h, m}, e, js}), l, bs, ha, Fl.Code.mat{a, k, h, m}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.norm{+a, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.norm{a, d}, e, js}), l, bs, ha, Fl.Code.norm{a, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.arm{a, k, n, h, o, m}, e, js}), l, bs, ha, Fl.Code.arm{a, k, n, h, o, m}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.more{+a, +h, +m}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.more{a, h, m}, e, js}), l, bs, ha, Fl.Code.more{a, h, m}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.num{+z, +a, +h, +m}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.num{z, a, h, m}, e, js}), l, bs, ha, Fl.Code.num{z, a, h, m}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.len{+a, +h, +m}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.len{a, h, m}, e, js}), l, bs, ha, Fl.Code.len{a, h, m}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.test{z, a, b, h, m}, e, js}), l, bs, ha, Fl.Code.test{z, a, b, h, m}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.at{a, k, i, h, m}, e, js}), l, bs, ha, Fl.Code.at{a, k, i, h, m}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.put{a, k, i, x, h, m}, e, js}), l, bs, ha, Fl.Code.put{a, k, i, x, h, m}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.push{+f, +as, +d}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.push{f, as, d}, e, js}), l, bs, ha, Fl.Code.push{f, as, d}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.eval{+a}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.eval{a}, e, js}), l, bs, ha, Fl.Code.eval{a}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.app{+d, +a, +b}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.app{d, a, b}, e, js}), l, bs, ha, Fl.Code.app{d, a, b}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.apply{+d, +a, +b}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.apply{d, a, b}, e, js}), l, bs, ha, Fl.Code.apply{d, a, b}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.jump{+f, +as}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.jump{f, as}, e, js}), l, bs, ha, Fl.Code.jump{f, as}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.min{+a, +b}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.min{a, b}, e, js}), l, bs, ha, Fl.Code.min{a, b}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.stuck{}:
      step.found(Fl.State.step(bs, Fl.State{Fl.Code.stuck{}, e, js}), l, bs, ha, Fl.Code.stuck{}, e, js, v, g, fs, Unit{}, {==}, r, ih)
    case Fl.Code.ret{+a}:
      ret.found(js, l, bs, ha, a, e, v, g, fs, r, ih)

def top.on(js: Ac.Fs(), +f: Fl.Frame, +c: Fl.Code, +e: Fl.Val) -> {Top(Wa.St(c, e, Bl.On(js, [f]))) == False{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def run.found(n: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), h: V.Eq(Fl.State.run(n, bs, Wa.St(c, e, Bl.On(js, [V.T()]))), At(v))) -> Found(bs, c, e, js, v, g, fs):
  match n:
    case 0n:
      isnt(Found(bs, c, e, js, v, g, fs), Wa.St(c, e, Bl.On(js, [V.T()])), At(v), z => Top(z), top.on(js, V.T(), c, e), {==}, h)
    case 1n+(+m):
      code.found(c, m, bs, ha, e, js, v, g, fs, h, +c2 => +e2 => +js2 => h2 => run.found(m, bs, ha, c2, e2, js2, v, g, fs, h2))

# FACT: the call of c with the values e gives v to each frame
def found(+bs: M.Bs(), +ha: V.Has.app(bs), +c: Fl.Code, +e: Fl.Val, +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), h: A.Ex(Nat, n => V.Eq(Fl.State.run(n, bs, Wa.St(c, e, [V.T()])), Fl.Step.ret(bs, v, [V.T()])))) -> Gc.Alt(T(Fl.Val.is_term(v)), Back(bs, Wa.St(c, e, Con{g, fs}), v, Con{g, fs})):
  (+n, q) = h
  run.found(n, bs, ha, c, e, Nil{}, v, g, fs, Equal.trans(Fl.Step, Fl.State.run(n, bs, Wa.St(c, e, [V.T()])), Fl.Step.ret(bs, v, [V.T()]), At(v), q, V.t.ends(bs, ha)(v)))
