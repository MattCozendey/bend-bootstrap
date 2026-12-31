# The same run with more frames below
# ==================================
#
# FACT step: a step on the frames js goes the same with the frames gs below them. When it would end with a value, this value goes to gs. FACT run: the same
# for a run. Only one case is left out: a last value on no frames that is no term, since a frame below can take a list. FACT split: a step on js with the
# frame f below ends with a value for f, or the frames stay above f. FACT last: a step ends with a value only on no frames, and only a ret, an eval, an apply or
# a min does.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ./alike.bend as A
import ./acts.bend as Ac
import ./one.bend as Oc
import ./walk.bend as Wa
import ../../Select/proofs/run_flow.bend as Rf

def F(b: Bool) -> Data:
  {b == False{} : Bool}

def Step.is_wrong(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

def Bs() -> Data:
  List<&2, Fl.Block>

def Fs() -> Data:
  List<&2, Fl.Frame>

def On(js: Fs(), gs: Fs()) -> Fs():
  List.append(&2, Fl.Frame, js, gs)

# s with the frames gs below
def Over(+bs: Bs(), s: Fl.Step, gs: Fs()) -> Fl.Step:
  match s:
    case Fl.Step.next{Fl.State{c, e, js}}:
      Fl.Step.next{Fl.State{c, e, On(js, gs)}}
    case Fl.Step.done{v}:
      Fl.Step.ret(bs, v, gs)
    case Fl.Step.stuck{}:
      Fl.Step.stuck{}
    case Fl.Step.wrong{}:
      Fl.Step.wrong{}

# The ways out of a block
# -----------------------

def start(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +bs: Bs(), +js: Fs(), +gs: Fs()) -> {Fl.Step.start(ok, c, vs, On(js, gs)) == Over(bs, Fl.Step.start(ok, c, vs, js), gs) : Fl.Step}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def enter(a: Maybe<&2, Fl.Block>, +bs: Bs(), +gs: Fs(), +w: Fl.Way, +vs: Fl.Val, +js: Fs()) -> {Fl.Step.enter(a, w, vs, On(js, gs)) == Over(bs, Fl.Step.enter(a, w, vs, js), gs) : Fl.Step}:
  match a:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, bs, js, gs)
    case None{}:
      {==}

def app.start(same: Bool, +ok: Bool, +c: Fl.Code, +vs: Fl.Val, +bs: Bs(), +js: Fs(), +gs: Fs()) -> {Fl.Step.app.if(same, ok, c, vs, On(js, gs)) == Over(bs, Fl.Step.app.if(same, ok, c, vs, js), gs) : Fl.Step}:
  match same:
    case True{}:
      start(ok, c, vs, bs, js, gs)
    case False{}:
      {==}

def app.enter(a: Maybe<&2, Fl.Block>, +bs: Bs(), +gs: Fs(), +d: Bool, +vs: Fl.Val, +js: Fs()) -> {Fl.Step.app.enter(a, d, vs, On(js, gs)) == Over(bs, Fl.Step.app.enter(a, d, vs, js), gs) : Fl.Step}:
  match a:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      app.start(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), c, vs, bs, js, gs)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      {==}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      {==}
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      {==}
    case None{}:
      {==}

def ret(+bs: Bs(), +gs: Fs(), +v: Fl.Val, js: Fs()) -> {Fl.Step.ret(bs, v, On(js, gs)) == Over(bs, Fl.Step.ret(bs, v, js), gs) : Fl.Step}:
  match js:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter(Fl.Block.find(bs, f), bs, gs, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest)

def eval.pair(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +bs: Bs(), +js: Fs(), +gs: Fs()) -> {Fl.Step.eval.pair(dead, q, a, b, On(js, gs)) == Over(bs, Fl.Step.eval.pair(dead, q, a, b, js), gs) : Fl.Step}:
  match dead:
    case True{}:
      {==}
    case False{}:
      {==}

def eval.two(+bs: Bs(), +gs: Fs(), t: Maybe<&2, Fl.Two>, +v: Fl.Val, +js: Fs()) -> {Fl.Step.eval.two(bs, t, v, On(js, gs)) == Over(bs, Fl.Step.eval.two(bs, t, v, js), gs) : Fl.Step}:
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      eval.pair(Cd.Quan.is_dead(q), q, a, b, bs, js, gs)
    case None{}:
      ret(bs, gs, v, js)

def rest.over(xs: Fl.Val, +t: Bool, +js: Fs(), +gs: Fs()) -> {Fl.Step.apply.rest(t, xs, On(js, gs)) == On(Fl.Step.apply.rest(t, xs, js), gs) : Fs()}:
  match xs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}

def eval(data: Bool, +bs: Bs(), +gs: Fs(), +v: Fl.Val, +js: Fs()) -> {Fl.Step.eval.if(data, bs, v, On(js, gs)) == Over(bs, Fl.Step.eval.if(data, bs, v, js), gs) : Fl.Step}:
  match data v:
    case True{} v0:
      ret(bs, gs, v0, js)
    case False{} Fl.Val.exp{+f, +vs}:
      enter(Fl.Block.find(bs, f), bs, gs, Fl.Way.exp{}, vs, js)
    case False{} Fl.Val.lab{+k}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.lab{k}), Fl.Val.lab{k}, js)
    case False{} Fl.Val.rfl{}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, js)
    case False{} Fl.Val.opq{}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, js)
    case False{} Fl.Val.tup{+q, +a, +b}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.tup{q, a, b}), Fl.Val.tup{q, a, b}, js)
    case False{} Fl.Val.ctor{+k, +vs}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.ctor{k, vs}), Fl.Val.ctor{k, vs}, js)
    case False{} Fl.Val.nat{+n}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.nat{n}), Fl.Val.nat{n}, js)
    case False{} Fl.Val.u32{+x}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.u32{x}), Fl.Val.u32{x}, js)
    case False{} Fl.Val.word{+n, +w}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.word{n, w}), Fl.Val.word{n, w}, js)
    case False{} Fl.Val.odd{+k}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.odd{k}), Fl.Val.odd{k}, js)
    case False{} Fl.Val.fun{+f, +vs}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.fun{f, vs}), Fl.Val.fun{f, vs}, js)
    case False{} Fl.Val.nil{}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, js)
    case False{} Fl.Val.con{+a, +b}:
      eval.two(bs, gs, Fl.Val.two(Fl.Val.con{a, b}), Fl.Val.con{a, b}, js)

def app(+bs: Bs(), +gs: Fs(), +d: Bool, f: Fl.Val, +x: Fl.Val, +js: Fs()) -> {Fl.Step.app(bs, d, f, x, On(js, gs)) == Over(bs, Fl.Step.app(bs, d, f, x, js), gs) : Fl.Step}:
  match f:
    case Fl.Val.fun{+h, +vs}:
      app.enter(Fl.Block.find(bs, h), bs, gs, d, Fl.Val.con{x, vs}, js)
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def apply.if(dead: Bool, t: Bool, +bs: Bs(), +gs: Fs(), +f: Fl.Val, +x: Fl.Val, +js: Fs()) -> {Fl.Step.apply.if(dead, t, bs, f, x, On(js, gs)) == Over(bs, Fl.Step.apply.if(dead, t, bs, f, x, js), gs) : Fl.Step}:
  match dead t:
    case True{} True{}:
      app(bs, gs, True{}, f, x, js)
    case True{} False{}:
      app(bs, gs, True{}, f, x, js)
    case False{} False{}:
      app(bs, gs, False{}, f, x, js)
    case False{} True{}:
      {==}

# the list of the arguments q, x and more
def apply.lab(+bs: Bs(), +gs: Fs(), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, y: Fl.Val, +js: Fs()) ->
  {Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, On(js, gs)) == Over(bs, Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, js), gs) : Fl.Step}:
  match y:
    case Fl.Val.con{+x, +rest}:
      %Equal.sym(Fs(), Fl.Step.apply.rest(t, rest, On(js, gs)), On(Fl.Step.apply.rest(t, rest, js), gs), rest.over(rest, t, js, gs)) :
        {Fl.Step.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, _) == Over(bs, Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, Fl.Val.con{x, rest}}, js), gs) : Fl.Step}
      apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, gs, f, x, Fl.Step.apply.rest(t, rest, js))
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}

def apply.con(+bs: Bs(), +gs: Fs(), +t: Bool, +f: Fl.Val, a: Fl.Val, +y: Fl.Val, +js: Fs()) ->
  {Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, On(js, gs)) == Over(bs, Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, js), gs) : Fl.Step}:
  match a:
    case Fl.Val.lab{+q}:
      apply.lab(bs, gs, t, f, q, y, js)
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}

def apply(+bs: Bs(), +gs: Fs(), +t: Bool, +f: Fl.Val, xs: Fl.Val, +js: Fs()) -> {Fl.Step.apply(bs, t, f, xs, On(js, gs)) == Over(bs, Fl.Step.apply(bs, t, f, xs, js), gs) : Fl.Step}:
  match xs:
    case Fl.Val.nil{}:
      ret(bs, gs, f, js)
    case Fl.Val.con{+a, +y}:
      apply.con(bs, gs, t, f, a, y, js)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}

def min.of(m: Maybe<Bk.Term>, +bs: Bs(), +gs: Fs(), +js: Fs()) -> {Fl.Step.min.of(m, bs, On(js, gs)) == Over(bs, Fl.Step.min.of(m, bs, js), gs) : Fl.Step}:
  match m:
    case Some{Bk.Term.Lab{+k}}:
      ret(bs, gs, Fl.Val.lab{k}, js)
    case Some{Bk.Term.Var{_}}:
      {==}
    case Some{Bk.Term.Ref{_}}:
      {==}
    case Some{Bk.Term.Ann{_, _}}:
      {==}
    case Some{Bk.Term.Let{_, _, _}}:
      {==}
    case Some{Bk.Term.Typ{_}}:
      {==}
    case Some{Bk.Term.Min{_, _}}:
      {==}
    case Some{Bk.Term.All{_, _, _}}:
      {==}
    case Some{Bk.Term.Lam{_, _}}:
      {==}
    case Some{Bk.Term.App{_, _, _}}:
      {==}
    case Some{Bk.Term.Sig{_, _, _}}:
      {==}
    case Some{Bk.Term.Tup{_, _, _}}:
      {==}
    case Some{Bk.Term.Prj{_}}:
      {==}
    case Some{Bk.Term.Enu{_}}:
      {==}
    case Some{Bk.Term.Mat{_, _, _}}:
      {==}
    case Some{Bk.Term.Efq{}}:
      {==}
    case Some{Bk.Term.Eql{_, _, _}}:
      {==}
    case Some{Bk.Term.Rfl{}}:
      {==}
    case Some{Bk.Term.Rwt{_, _, _}}:
      {==}
    case None{}:
      {==}

def min.lab(+i: List<&2, Word(8n)>, b: Fl.Val, +bs: Bs(), +gs: Fs(), +js: Fs()) -> {Fl.Step.min(Fl.Val.lab{i}, b, bs, On(js, gs)) == Over(bs, Fl.Step.min(Fl.Val.lab{i}, b, bs, js), gs) : Fl.Step}:
  match b:
    case Fl.Val.lab{+j}:
      min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, gs, js)
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def min(a: Fl.Val, +b: Fl.Val, +bs: Bs(), +gs: Fs(), +js: Fs()) -> {Fl.Step.min(a, b, bs, On(js, gs)) == Over(bs, Fl.Step.min(a, b, bs, js), gs) : Fl.Step}:
  match a:
    case Fl.Val.lab{+i}:
      min.lab(i, b, bs, gs, js)
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

# One step
# --------

def with(m: Maybe<&2, Fl.Val>, +bs: Bs(), +gs: Fs(), -k: Fl.Val -> Fl.Step, -l: Fl.Val -> Fl.Step, h: @+v: Fl.Val -> {k(v) == Over(bs, l(v), gs) : Fl.Step}) -> {Fl.Step.with(m, k) == Over(bs, Fl.Step.with(m, l), gs) : Fl.Step}:
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      {==}

def with2(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +bs: Bs(), +gs: Fs(), -k: Fl.Val -> Fl.Val -> Fl.Step, -l: Fl.Val -> Fl.Val -> Fl.Step, h: @+v: Fl.Val -> @+w: Fl.Val -> {k(v)(w) == Over(bs, l(v)(w), gs) : Fl.Step}) ->
  {Fl.Step.with2(m, n, k) == Over(bs, Fl.Step.with2(m, n, l), gs) : Fl.Step}:
  match m n:
    case Some{+v} Some{+w}:
      h(v, w)
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

# c gives its value to the first of the frames js, and there is none
def Is.last(c: Fl.Code, js: Fs()) -> Bool:
  match c js:
    case Fl.Code.ret{_} Nil{}:
      True{}
    case _ _:
      False{}

# then it is not wrong (b)
def Last(t: Bool, b: Bool) -> Data:
  match t:
    case True{}:
      F(b)
    case False{}:
      Unit

def last.of(t: Bool, -b: Bool, h: F(b)) -> Last(t, b):
  match t:
    case True{}:
      h
    case False{}:
      Unit{}

# the step of c on js
def Goes(+bs: Bs(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +gs: Fs()) -> Type:
  Last(Is.last(c, js), Step.is_wrong(Fl.State.step(bs, Fl.State{c, e, js}))) -> {Fl.State.step(bs, Fl.State{c, e, On(js, gs)}) == Over(bs, Fl.State.step(bs, Fl.State{c, e, js}), gs) : Fl.Step}

def act.over(o: Ac.Act, +e: Fl.Val, +bs: Bs(), +js: Fs(), +gs: Fs()) -> {Ac.Act.step(o, e, On(js, gs)) == Over(bs, Ac.Act.step(o, e, js), gs) : Fl.Step}:
  match o:
    case Ac.Act.stay{_}:
      {==}
    case Ac.Act.bind{_, _}:
      {==}
    case Ac.Act.stuck{}:
      {==}
    case Ac.Act.wrong{}:
      {==}

def first(-A: Data, -B: Data, h: K.P2(A, B)) -> A:
  (a, _) = h
  a

# an instruction inside a block does not look at the frames
def inner(+bs: Bs(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +gs: Fs(), +t: A.T(Ac.Head(c, Nil{}))) -> Goes(bs, c, e, js, gs):
  _ => (%Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, On(js, gs)}), Ac.Act.step(Wa.Does(bs, c, Nil{}, e, t), e, On(js, gs)), Wa.does(bs, c, Nil{}, e, t, Wa.Does(bs, c, Nil{}, e, t), {==}, e, A.same.refl(Nil{}, e), On(js, gs))) : {_ == Over(bs, Fl.State.step(bs, Fl.State{c, e, js}), gs) : Fl.Step};
    (%Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, js}), Ac.Act.step(Wa.Does(bs, c, Nil{}, e, t), e, js), Wa.does(bs, c, Nil{}, e, t, Wa.Does(bs, c, Nil{}, e, t), {==}, e, A.same.refl(Nil{}, e), js)) : {Ac.Act.step(Wa.Does(bs, c, Nil{}, e, t), e, On(js, gs)) == Over(bs, _, gs) : Fl.Step};
      act.over(Wa.Does(bs, c, Nil{}, e, t), e, bs, js, gs)))

# the step of a state that is fine or not (b), with the frames gs and without
def Fine.over(b: Bool, +bs: Bs(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +gs: Fs()) -> Data:
  {Fl.State.step.if(b, bs, Fl.State{c, e, On(js, gs)}) == Over(bs, Fl.State.step.if(b, bs, Fl.State{c, e, js}), gs) : Fl.Step}

def fine.over(b: Bool, +bs: Bs(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +gs: Fs(), h: {Fl.State.step.of(bs, Fl.State{c, e, On(js, gs)}) == Over(bs, Fl.State.step.of(bs, Fl.State{c, e, js}), gs) : Fl.Step}) -> Fine.over(b, bs, c, e, js, gs):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def ret.over(+bs: Bs(), +a: Fl.Atom, +e: Fl.Val, +js: Fs(), +gs: Fs()) -> {Fl.State.step.of(bs, Fl.State{Fl.Code.ret{a}, e, On(js, gs)}) == Over(bs, Fl.State.step.of(bs, Fl.State{Fl.Code.ret{a}, e, js}), gs) : Fl.Step}:
  with(Fl.Atom.val(e, a), bs, gs, v => Fl.Step.ret(bs, v, On(js, gs)), v => Fl.Step.ret(bs, v, js), +v => ret(bs, gs, v, js))

# the last value of js is a term, since the step is not wrong
def ret.last(b: Bool, +bs: Bs(), +a: Fl.Atom, +e: Fl.Val, +gs: Fs(), n: F(Step.is_wrong(Fl.State.step.if(b, bs, Fl.State{Fl.Code.ret{a}, e, Nil{}})))) ->
  {Fl.State.step.if(True{}, bs, Fl.State{Fl.Code.ret{a}, e, gs}) == Over(bs, Fl.State.step.if(b, bs, Fl.State{Fl.Code.ret{a}, e, Nil{}}), gs) : Fl.Step}:
  match b:
    case True{}:
      ret.over(bs, a, e, Nil{}, gs)
    case False{}:
      K.ft({Fl.State.step.if(True{}, bs, Fl.State{Fl.Code.ret{a}, e, gs}) == Over(bs, Fl.Step.wrong{}, gs) : Fl.Step}, n)

def ret.goes(js: Fs(), gs: Fs(), +bs: Bs(), +a: Fl.Atom, +e: Fl.Val) -> Goes(bs, Fl.Code.ret{a}, e, js, gs):
  match js gs:
    case Con{+f, +rest} +gs0:
      _ => fine.over(True{}, bs, Fl.Code.ret{a}, e, Con{f, rest}, gs0, ret.over(bs, a, e, Con{f, rest}, gs0))
    case Nil{} Nil{}:
      _ => fine.over(Fl.Atom.is_term(e, a), bs, Fl.Code.ret{a}, e, Nil{}, Nil{}, ret.over(bs, a, e, Nil{}, Nil{}))
    case Nil{} Con{+g, +rest}:
      n => ret.last(Fl.Atom.is_term(e, a), bs, a, e, Con{g, rest}, n)

def push.goes(m: Maybe<&2, Fl.Val>, +f: Nt.Fn, +d: Fl.Code, +e: Fl.Val, +bs: Bs(), +js: Fs(), +gs: Fs()) ->
  {Fl.Step.with(m, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, On(js, gs)}}}) == Over(bs, Fl.Step.with(m, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, js}}}), gs) : Fl.Step}:
  match m:
    case Some{+vs}:
      {==}
    case None{}:
      {==}

# FACT
def step(c: Fl.Code, +bs: Bs(), +e: Fl.Val, +js: Fs(), +gs: Fs()) -> Goes(bs, c, e, js, gs):
  match c:
    case Fl.Code.ret{+a}:
      ret.goes(js, gs, bs, a, e)
    case Fl.Code.eval{+a}:
      _ => fine.over(Fl.Atom.is_term(e, a), bs, Fl.Code.eval{a}, e, js, gs, with(Fl.Atom.val(e, a), bs, gs, v => Fl.Step.eval(bs, v, On(js, gs)), v => Fl.Step.eval(bs, v, js), +v => eval(Fl.Val.is_data(v), bs, gs, v, js)))
    case Fl.Code.app{+d, +f, +x}:
      _ => fine.over(Fl.Atom.is_term(e, f), bs, Fl.Code.app{d, f, x}, e, js, gs,
        with2(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, gs, h => y => Fl.Step.app(bs, d, h, y, On(js, gs)), h => y => Fl.Step.app(bs, d, h, y, js), +h => +y => app(bs, gs, d, h, y, js)))
    case Fl.Code.apply{+t, +f, +p}:
      _ => fine.over(Fl.Atom.is_term(e, f), bs, Fl.Code.apply{t, f, p}, e, js, gs,
        with2(Fl.Atom.val(e, f), Fl.Atom.val(e, p), bs, gs, h => xs => Fl.Step.apply(bs, t, h, xs, On(js, gs)), h => xs => Fl.Step.apply(bs, t, h, xs, js), +h => +xs => apply(bs, gs, t, h, xs, js)))
    case Fl.Code.jump{+f, +as}:
      _ => with(Fl.Atom.vals(e, as), bs, gs, vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, On(js, gs)), vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, js), +vs => enter(Fl.Block.find(bs, f), bs, gs, Fl.Way.run{}, vs, js))
    case Fl.Code.min{+a, +b}:
      _ => fine.over(Fl.Atom.is_term(e, a) && Fl.Atom.is_term(e, b), bs, Fl.Code.min{a, b}, e, js, gs,
        with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, gs, x => y => Fl.Step.min(x, y, bs, On(js, gs)), x => y => Fl.Step.min(x, y, bs, js), +x => +y => min(x, y, bs, gs, js)))
    case Fl.Code.push{+f, +as, +d}:
      _ => push.goes(Fl.Atom.vals(e, as), f, d, e, bs, js, gs)
    case Fl.Code.stuck{}:
      _ => {==}
    case Fl.Code.op{+a, +b}:
      inner(bs, Fl.Code.op{a, b}, e, js, gs, first(A.T(Ac.Head(Fl.Code.op{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.op{a, b})))
    case Fl.Code.open{+a, +b}:
      inner(bs, Fl.Code.open{a, b}, e, js, gs, first(A.T(Ac.Head(Fl.Code.open{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.open{a, b})))
    case Fl.Code.split{+a, +b, +d}:
      inner(bs, Fl.Code.split{a, b, d}, e, js, gs, first(A.T(Ac.Head(Fl.Code.split{a, b, d}, Nil{})), Ac.Sees(d, Nil{}), Oc.sees.nil(Fl.Code.split{a, b, d})))
    case Fl.Code.unpair{+a, +b}:
      inner(bs, Fl.Code.unpair{a, b}, e, js, gs, first(A.T(Ac.Head(Fl.Code.unpair{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.unpair{a, b})))
    case Fl.Code.pair{+a, +b, +d}:
      inner(bs, Fl.Code.pair{a, b, d}, e, js, gs, first(A.T(Ac.Head(Fl.Code.pair{a, b, d}, Nil{})), Ac.Sees(d, Nil{}), Oc.sees.nil(Fl.Code.pair{a, b, d})))
    case Fl.Code.data{+a, +b}:
      inner(bs, Fl.Code.data{a, b}, e, js, gs, first(A.T(Ac.Head(Fl.Code.data{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.data{a, b})))
    case Fl.Code.rfl{+a, +b}:
      inner(bs, Fl.Code.rfl{a, b}, e, js, gs, first(A.T(Ac.Head(Fl.Code.rfl{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.rfl{a, b})))
    case Fl.Code.mat{+a, +b, +d, +g}:
      inner(bs, Fl.Code.mat{a, b, d, g}, e, js, gs, first(A.T(Ac.Head(Fl.Code.mat{a, b, d, g}, Nil{})), K.P2(Ac.Sees(d, Nil{}), Ac.Sees(g, Nil{})), Oc.sees.nil(Fl.Code.mat{a, b, d, g})))
    case Fl.Code.norm{+a, +b}:
      inner(bs, Fl.Code.norm{a, b}, e, js, gs, first(A.T(Ac.Head(Fl.Code.norm{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.norm{a, b})))
    case Fl.Code.more{+a, +b, +d}:
      inner(bs, Fl.Code.more{a, b, d}, e, js, gs, first(A.T(Ac.Head(Fl.Code.more{a, b, d}, Nil{})), K.P2(Ac.Sees(b, Nil{}), Ac.Sees(d, Nil{})), Oc.sees.nil(Fl.Code.more{a, b, d})))
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m}:
      inner(bs, Fl.Code.arm{a, b, d, g, h, m}, e, js, gs, first(A.T(Ac.Head(Fl.Code.arm{a, b, d, g, h, m}, Nil{})), K.P2(Ac.Sees(g, Nil{}), K.P2(Ac.Sees(h, Nil{}), Ac.Sees(m, Nil{}))), Oc.sees.nil(Fl.Code.arm{a, b, d, g, h, m})))
    case Fl.Code.num{+a, +b, +d, +g}:
      inner(bs, Fl.Code.num{a, b, d, g}, e, js, gs, first(A.T(Ac.Head(Fl.Code.num{a, b, d, g}, Nil{})), K.P2(Ac.Sees(d, Nil{}), Ac.Sees(g, Nil{})), Oc.sees.nil(Fl.Code.num{a, b, d, g})))
    case Fl.Code.test{+a, +b, +d, +g, +h}:
      inner(bs, Fl.Code.test{a, b, d, g, h}, e, js, gs, first(A.T(Ac.Head(Fl.Code.test{a, b, d, g, h}, Nil{})), K.P2(Ac.Sees(g, Nil{}), Ac.Sees(h, Nil{})), Oc.sees.nil(Fl.Code.test{a, b, d, g, h})))
    case Fl.Code.len{+a, +b, +d}:
      inner(bs, Fl.Code.len{a, b, d}, e, js, gs, first(A.T(Ac.Head(Fl.Code.len{a, b, d}, Nil{})), K.P2(Ac.Sees(b, Nil{}), Ac.Sees(d, Nil{})), Oc.sees.nil(Fl.Code.len{a, b, d})))
    case Fl.Code.at{+a, +b, +d, +g, +h}:
      inner(bs, Fl.Code.at{a, b, d, g, h}, e, js, gs, first(A.T(Ac.Head(Fl.Code.at{a, b, d, g, h}, Nil{})), K.P2(Ac.Sees(g, Nil{}), Ac.Sees(h, Nil{})), Oc.sees.nil(Fl.Code.at{a, b, d, g, h})))
    case Fl.Code.put{+a, +b, +d, +g, +h, +m}:
      inner(bs, Fl.Code.put{a, b, d, g, h, m}, e, js, gs, first(A.T(Ac.Head(Fl.Code.put{a, b, d, g, h, m}, Nil{})), K.P2(Ac.Sees(h, Nil{}), Ac.Sees(m, Nil{})), Oc.sees.nil(Fl.Code.put{a, b, d, g, h, m})))

# A run
# -----

def Comes(+n: Nat, +bs: Bs(), +t: Fl.Step, +gs: Fs(), +u: Fl.State) -> Data:
  {Fl.State.run(n, bs, Over(bs, t, gs)) == Over(bs, Fl.Step.next{u}, gs) : Fl.Step}

def ends.not(-G: Type, n: Nat, +bs: Bs(), t: Fl.Step, +u: Fl.State, +z: {Rf.is_next(t) == False{} : Bool}, e: {Fl.State.run(n, bs, t) == Fl.Step.next{u} : Fl.Step}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Rf.is_next(t), True{}, Equal.sym(Bool, Rf.is_next(t), False{}, z),
    Equal.cong(Fl.Step, Bool, x => Rf.is_next(x), t, Fl.Step.next{u}, Equal.trans(Fl.Step, t, Fl.State.run(n, bs, t), Fl.Step.next{u}, Equal.sym(Fl.Step, Fl.State.run(n, bs, t), t, Rf.run.end(n, bs, t, z)), e))))

def not.wrong(s: Fl.Step, +n: Nat, +bs: Bs(), +u: Fl.State, +e: {Fl.State.run(n, bs, s) == Fl.Step.next{u} : Fl.Step}) -> F(Step.is_wrong(s)):
  match s:
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      ends.not(F(True{}), n, bs, Fl.Step.wrong{}, u, {==}, e)

# FACT: a run that comes to the state u from t comes to u from t on more frames
def run(n: Nat, +bs: Bs(), t: Fl.Step, +gs: Fs(), +u: Fl.State, +e: {Fl.State.run(n, bs, t) == Fl.Step.next{u} : Fl.Step}) -> Comes(n, bs, t, gs, u):
  match n t:
    case 0n Fl.Step.next{+s}:
      Equal.cong(Fl.Step, Fl.Step, x => Over(bs, x, gs), Fl.Step.next{s}, Fl.Step.next{u}, e)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +v, +js}}:
      +s = Fl.State.step(bs, Fl.State{c, v, js})
      %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, v, On(js, gs)}), Over(bs, s, gs), step(c, bs, v, js, gs)(last.of(Is.last(c, js), Step.is_wrong(s), not.wrong(s, m, bs, u, e)))) : {Fl.State.run(m, bs, _) == Over(bs, Fl.Step.next{u}, gs) : Fl.Step}
      run(m, bs, s, gs, u, e)
    case 0n Fl.Step.done{+v}:
      ends.not(Comes(0n, bs, Fl.Step.done{v}, gs, u), 0n, bs, Fl.Step.done{v}, u, {==}, e)
    case 1n+(+m) Fl.Step.done{+v}:
      ends.not(Comes(1n+m, bs, Fl.Step.done{v}, gs, u), 1n+m, bs, Fl.Step.done{v}, u, {==}, e)
    case 0n Fl.Step.stuck{}:
      ends.not(Comes(0n, bs, Fl.Step.stuck{}, gs, u), 0n, bs, Fl.Step.stuck{}, u, {==}, e)
    case 1n+(+m) Fl.Step.stuck{}:
      ends.not(Comes(1n+m, bs, Fl.Step.stuck{}, gs, u), 1n+m, bs, Fl.Step.stuck{}, u, {==}, e)
    case 0n Fl.Step.wrong{}:
      ends.not(Comes(0n, bs, Fl.Step.wrong{}, gs, u), 0n, bs, Fl.Step.wrong{}, u, {==}, e)
    case 1n+(+m) Fl.Step.wrong{}:
      ends.not(Comes(1n+m, bs, Fl.Step.wrong{}, gs, u), 1n+m, bs, Fl.Step.wrong{}, u, {==}, e)

# The last step
# -------------

def is_done(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case _:
      False{}

def is_nil(js: Fs()) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the instructions that can give a value to the frames
def Is.end(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.ret{_}:
      True{}
    case Fl.Code.eval{_}:
      True{}
    case Fl.Code.apply{_, _, _}:
      True{}
    case Fl.Code.min{_, _}:
      True{}
    case _:
      False{}

# the step s is an end with a value only if z holds
def Only(z: Bool, s: Fl.Step) -> Data:
  A.T(Bool.or(Bool.not(is_done(s)), z))

def start.last(ok: Bool, -c: Fl.Code, -vs: Fl.Val, -js: Fs(), -z: Bool) -> Only(z, Fl.Step.start(ok, c, vs, js)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def enter.last(a: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, -js: Fs(), -z: Bool) -> Only(z, Fl.Step.enter(a, w, vs, js)):
  match a:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start.last(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, js, z)
    case None{}:
      {==}

def same.last(same: Bool, +ok: Bool, -c: Fl.Code, -vs: Fl.Val, -js: Fs(), -z: Bool) -> Only(z, Fl.Step.app.if(same, ok, c, vs, js)):
  match same:
    case True{}:
      start.last(ok, c, vs, js, z)
    case False{}:
      {==}

def fun.last(a: Maybe<&2, Fl.Block>, +d: Bool, +vs: Fl.Val, -js: Fs(), -z: Bool) -> Only(z, Fl.Step.app.enter(a, d, vs, js)):
  match a:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      same.last(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), c, vs, js, z)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      {==}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      {==}
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      {==}
    case None{}:
      {==}

def app.last(+bs: Bs(), +d: Bool, f: Fl.Val, +x: Fl.Val, -js: Fs(), -z: Bool) -> Only(z, Fl.Step.app(bs, d, f, x, js)):
  match f:
    case Fl.Val.fun{+h, +vs}:
      fun.last(Fl.Block.find(bs, h), d, Fl.Val.con{x, vs}, js, z)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def back.last(+bs: Bs(), +v: Fl.Val, js: Fs()) -> Only(is_nil(js), Fl.Step.ret(bs, v, js)):
  match js:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter.last(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest, False{})

def pair.last(dead: Bool, -q: Bk.Quan, -a: Fl.Val, -b: Fl.Val, -js: Fs(), -z: Bool) -> Only(z, Fl.Step.eval.pair(dead, q, a, b, js)):
  match dead:
    case True{}:
      {==}
    case False{}:
      {==}

def two.last(t: Maybe<&2, Fl.Two>, +bs: Bs(), +v: Fl.Val, +js: Fs()) -> Only(is_nil(js), Fl.Step.eval.two(bs, t, v, js)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair.last(Cd.Quan.is_dead(q), q, a, b, js, is_nil(js))
    case None{}:
      back.last(bs, v, js)

def eval.last(data: Bool, +bs: Bs(), v: Fl.Val, +js: Fs()) -> Only(is_nil(js), Fl.Step.eval.if(data, bs, v, js)):
  match data v:
    case True{} +v0:
      back.last(bs, v0, js)
    case False{} Fl.Val.exp{+f, +vs}:
      enter.last(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, js, is_nil(js))
    case False{} Fl.Val.lab{+x0}:
      two.last(Fl.Val.two(Fl.Val.lab{x0}), bs, Fl.Val.lab{x0}, js)
    case False{} Fl.Val.rfl{}:
      two.last(Fl.Val.two(Fl.Val.rfl{}), bs, Fl.Val.rfl{}, js)
    case False{} Fl.Val.opq{}:
      two.last(Fl.Val.two(Fl.Val.opq{}), bs, Fl.Val.opq{}, js)
    case False{} Fl.Val.tup{+x0, +x1, +x2}:
      two.last(Fl.Val.two(Fl.Val.tup{x0, x1, x2}), bs, Fl.Val.tup{x0, x1, x2}, js)
    case False{} Fl.Val.ctor{+x0, +x1}:
      two.last(Fl.Val.two(Fl.Val.ctor{x0, x1}), bs, Fl.Val.ctor{x0, x1}, js)
    case False{} Fl.Val.nat{+x0}:
      two.last(Fl.Val.two(Fl.Val.nat{x0}), bs, Fl.Val.nat{x0}, js)
    case False{} Fl.Val.u32{+x0}:
      two.last(Fl.Val.two(Fl.Val.u32{x0}), bs, Fl.Val.u32{x0}, js)
    case False{} Fl.Val.word{+x0, +x1}:
      two.last(Fl.Val.two(Fl.Val.word{x0, x1}), bs, Fl.Val.word{x0, x1}, js)
    case False{} Fl.Val.odd{+x0}:
      two.last(Fl.Val.two(Fl.Val.odd{x0}), bs, Fl.Val.odd{x0}, js)
    case False{} Fl.Val.fun{+x0, +x1}:
      two.last(Fl.Val.two(Fl.Val.fun{x0, x1}), bs, Fl.Val.fun{x0, x1}, js)
    case False{} Fl.Val.nil{}:
      two.last(Fl.Val.two(Fl.Val.nil{}), bs, Fl.Val.nil{}, js)
    case False{} Fl.Val.con{+x0, +x1}:
      two.last(Fl.Val.two(Fl.Val.con{x0, x1}), bs, Fl.Val.con{x0, x1}, js)

def dead.last(dead: Bool, t: Bool, +bs: Bs(), +f: Fl.Val, +x: Fl.Val, -js: Fs(), -z: Bool) -> Only(z, Fl.Step.apply.if(dead, t, bs, f, x, js)):
  match dead t:
    case True{} True{}:
      app.last(bs, True{}, f, x, js, z)
    case True{} False{}:
      app.last(bs, True{}, f, x, js, z)
    case False{} False{}:
      app.last(bs, False{}, f, x, js, z)
    case False{} True{}:
      {==}

def lab.last(+bs: Bs(), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, y: Fl.Val, +js: Fs(), -z: Bool) -> Only(z, Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, js)):
  match y:
    case Fl.Val.con{+x, +rest}:
      dead.last(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, Fl.Step.apply.rest(t, rest, js), z)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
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

def con.last(+bs: Bs(), +t: Bool, +f: Fl.Val, a: Fl.Val, +y: Fl.Val, +js: Fs(), -z: Bool) -> Only(z, Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, js)):
  match a:
    case Fl.Val.lab{+q}:
      lab.last(bs, t, f, q, y, js, z)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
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

def apply.last(+bs: Bs(), +t: Bool, +f: Fl.Val, xs: Fl.Val, +js: Fs()) -> Only(is_nil(js), Fl.Step.apply(bs, t, f, xs, js)):
  match xs:
    case Fl.Val.nil{}:
      back.last(bs, f, js)
    case Fl.Val.con{+a, +y}:
      con.last(bs, t, f, a, y, js, is_nil(js))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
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

def meet.last(m: Maybe<Bk.Term>, +bs: Bs(), +js: Fs()) -> Only(is_nil(js), Fl.Step.min.of(m, bs, js)):
  match m:
    case Some{Bk.Term.Lab{+k}}:
      back.last(bs, Fl.Val.lab{k}, js)
    case Some{Bk.Term.Var{_}}:
      {==}
    case Some{Bk.Term.Ref{_}}:
      {==}
    case Some{Bk.Term.Ann{_, _}}:
      {==}
    case Some{Bk.Term.Let{_, _, _}}:
      {==}
    case Some{Bk.Term.Typ{_}}:
      {==}
    case Some{Bk.Term.Min{_, _}}:
      {==}
    case Some{Bk.Term.All{_, _, _}}:
      {==}
    case Some{Bk.Term.Lam{_, _}}:
      {==}
    case Some{Bk.Term.App{_, _, _}}:
      {==}
    case Some{Bk.Term.Sig{_, _, _}}:
      {==}
    case Some{Bk.Term.Tup{_, _, _}}:
      {==}
    case Some{Bk.Term.Prj{_}}:
      {==}
    case Some{Bk.Term.Enu{_}}:
      {==}
    case Some{Bk.Term.Mat{_, _, _}}:
      {==}
    case Some{Bk.Term.Efq{}}:
      {==}
    case Some{Bk.Term.Eql{_, _, _}}:
      {==}
    case Some{Bk.Term.Rfl{}}:
      {==}
    case Some{Bk.Term.Rwt{_, _, _}}:
      {==}
    case None{}:
      {==}

def label.last(+i: List<&2, Word(8n)>, b: Fl.Val, +bs: Bs(), +js: Fs()) -> Only(is_nil(js), Fl.Step.min(Fl.Val.lab{i}, b, bs, js)):
  match b:
    case Fl.Val.lab{+j}:
      meet.last(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, js)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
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

def min.last(a: Fl.Val, +b: Fl.Val, +bs: Bs(), +js: Fs()) -> Only(is_nil(js), Fl.Step.min(a, b, bs, js)):
  match a:
    case Fl.Val.lab{+i}:
      label.last(i, b, bs, js)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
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

def with.last(m: Maybe<&2, Fl.Val>, -k: Fl.Val -> Fl.Step, -z: Bool, h: @+v: Fl.Val -> Only(z, k(v))) -> Only(z, Fl.Step.with(m, k)):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      {==}

def with2.last(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -k: Fl.Val -> Fl.Val -> Fl.Step, -z: Bool, h: @+v: Fl.Val -> @+w: Fl.Val -> Only(z, k(v)(w))) -> Only(z, Fl.Step.with2(m, n, k)):
  match m n:
    case Some{+v} Some{+w}:
      h(v, w)
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def gate.last(b: Bool, +bs: Bs(), +s: Fl.State, -z: Bool, h: Only(z, Fl.State.step.of(bs, s))) -> Only(z, Fl.State.step.if(b, bs, s)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def act.last(o: Ac.Act, -e: Fl.Val, -js: Fs(), -z: Bool) -> Only(z, Ac.Act.step(o, e, js)):
  match o:
    case Ac.Act.stay{_}:
      {==}
    case Ac.Act.bind{_, _}:
      {==}
    case Ac.Act.stuck{}:
      {==}
    case Ac.Act.wrong{}:
      {==}

def inner.last(+bs: Bs(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +t: A.T(Ac.Head(c, Nil{})), -z: Bool) -> Only(z, Fl.State.step(bs, Fl.State{c, e, js})):
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, js}), Ac.Act.step(Wa.Does(bs, c, Nil{}, e, t), e, js), Wa.does(bs, c, Nil{}, e, t, Wa.Does(bs, c, Nil{}, e, t), {==}, e, A.same.refl(Nil{}, e), js)) : Only(z, _)
  act.last(Wa.Does(bs, c, Nil{}, e, t), e, js, z)

# c can end with a value on the frames js
def Quits(c: Fl.Code, js: Fs()) -> Bool:
  Bool.and(Is.end(c), is_nil(js))

# FACT: only an instruction of Is.end on no frames ends the run with a value
def last(c: Fl.Code, +bs: Bs(), +e: Fl.Val, +js: Fs()) -> Only(Quits(c, js), Fl.State.step(bs, Fl.State{c, e, js})):
  match c:
    case Fl.Code.ret{+a}:
      gate.last(Fl.State.is_fine(Fl.State{Fl.Code.ret{a}, e, js}), bs, Fl.State{Fl.Code.ret{a}, e, js}, is_nil(js), with.last(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, js), is_nil(js), +v => back.last(bs, v, js)))
    case Fl.Code.eval{+a}:
      gate.last(Fl.Atom.is_term(e, a), bs, Fl.State{Fl.Code.eval{a}, e, js}, is_nil(js), with.last(Fl.Atom.val(e, a), v => Fl.Step.eval(bs, v, js), is_nil(js), +v => eval.last(Fl.Val.is_data(v), bs, v, js)))
    case Fl.Code.apply{+t, +f, +p}:
      gate.last(Fl.Atom.is_term(e, f), bs, Fl.State{Fl.Code.apply{t, f, p}, e, js}, is_nil(js), with2.last(Fl.Atom.val(e, f), Fl.Atom.val(e, p), h => xs => Fl.Step.apply(bs, t, h, xs, js), is_nil(js), +h => +xs => apply.last(bs, t, h, xs, js)))
    case Fl.Code.min{+a, +b}:
      gate.last(Fl.Atom.is_term(e, a) && Fl.Atom.is_term(e, b), bs, Fl.State{Fl.Code.min{a, b}, e, js}, is_nil(js), with2.last(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Step.min(x, y, bs, js), is_nil(js), +x => +y => min.last(x, y, bs, js)))
    case Fl.Code.app{+d, +f, +x}:
      gate.last(Fl.Atom.is_term(e, f), bs, Fl.State{Fl.Code.app{d, f, x}, e, js}, False{}, with2.last(Fl.Atom.val(e, f), Fl.Atom.val(e, x), h => y => Fl.Step.app(bs, d, h, y, js), False{}, +h => +y => app.last(bs, d, h, y, js, False{})))
    case Fl.Code.jump{+f, +as}:
      with.last(Fl.Atom.vals(e, as), vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, js), False{}, +vs => enter.last(Fl.Block.find(bs, f), Fl.Way.run{}, vs, js, False{}))
    case Fl.Code.push{+f, +as, +d}:
      with.last(Fl.Atom.vals(e, as), vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, js}}}, False{}, +vs => {==})
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{+a, +b}:
      inner.last(bs, Fl.Code.op{a, b}, e, js, first(A.T(Ac.Head(Fl.Code.op{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.op{a, b})), False{})
    case Fl.Code.open{+a, +b}:
      inner.last(bs, Fl.Code.open{a, b}, e, js, first(A.T(Ac.Head(Fl.Code.open{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.open{a, b})), False{})
    case Fl.Code.split{+a, +b, +d}:
      inner.last(bs, Fl.Code.split{a, b, d}, e, js, first(A.T(Ac.Head(Fl.Code.split{a, b, d}, Nil{})), Ac.Sees(d, Nil{}), Oc.sees.nil(Fl.Code.split{a, b, d})), False{})
    case Fl.Code.unpair{+a, +b}:
      inner.last(bs, Fl.Code.unpair{a, b}, e, js, first(A.T(Ac.Head(Fl.Code.unpair{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.unpair{a, b})), False{})
    case Fl.Code.pair{+a, +b, +d}:
      inner.last(bs, Fl.Code.pair{a, b, d}, e, js, first(A.T(Ac.Head(Fl.Code.pair{a, b, d}, Nil{})), Ac.Sees(d, Nil{}), Oc.sees.nil(Fl.Code.pair{a, b, d})), False{})
    case Fl.Code.data{+a, +b}:
      inner.last(bs, Fl.Code.data{a, b}, e, js, first(A.T(Ac.Head(Fl.Code.data{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.data{a, b})), False{})
    case Fl.Code.rfl{+a, +b}:
      inner.last(bs, Fl.Code.rfl{a, b}, e, js, first(A.T(Ac.Head(Fl.Code.rfl{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.rfl{a, b})), False{})
    case Fl.Code.mat{+a, +b, +d, +g}:
      inner.last(bs, Fl.Code.mat{a, b, d, g}, e, js, first(A.T(Ac.Head(Fl.Code.mat{a, b, d, g}, Nil{})), K.P2(Ac.Sees(d, Nil{}), Ac.Sees(g, Nil{})), Oc.sees.nil(Fl.Code.mat{a, b, d, g})), False{})
    case Fl.Code.norm{+a, +b}:
      inner.last(bs, Fl.Code.norm{a, b}, e, js, first(A.T(Ac.Head(Fl.Code.norm{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.norm{a, b})), False{})
    case Fl.Code.more{+a, +b, +d}:
      inner.last(bs, Fl.Code.more{a, b, d}, e, js, first(A.T(Ac.Head(Fl.Code.more{a, b, d}, Nil{})), K.P2(Ac.Sees(b, Nil{}), Ac.Sees(d, Nil{})), Oc.sees.nil(Fl.Code.more{a, b, d})), False{})
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m}:
      inner.last(bs, Fl.Code.arm{a, b, d, g, h, m}, e, js, first(A.T(Ac.Head(Fl.Code.arm{a, b, d, g, h, m}, Nil{})), K.P2(Ac.Sees(g, Nil{}), K.P2(Ac.Sees(h, Nil{}), Ac.Sees(m, Nil{}))), Oc.sees.nil(Fl.Code.arm{a, b, d, g, h, m})), False{})
    case Fl.Code.num{+a, +b, +d, +g}:
      inner.last(bs, Fl.Code.num{a, b, d, g}, e, js, first(A.T(Ac.Head(Fl.Code.num{a, b, d, g}, Nil{})), K.P2(Ac.Sees(d, Nil{}), Ac.Sees(g, Nil{})), Oc.sees.nil(Fl.Code.num{a, b, d, g})), False{})
    case Fl.Code.test{+a, +b, +d, +g, +h}:
      inner.last(bs, Fl.Code.test{a, b, d, g, h}, e, js, first(A.T(Ac.Head(Fl.Code.test{a, b, d, g, h}, Nil{})), K.P2(Ac.Sees(g, Nil{}), Ac.Sees(h, Nil{})), Oc.sees.nil(Fl.Code.test{a, b, d, g, h})), False{})
    case Fl.Code.len{+a, +b, +d}:
      inner.last(bs, Fl.Code.len{a, b, d}, e, js, first(A.T(Ac.Head(Fl.Code.len{a, b, d}, Nil{})), K.P2(Ac.Sees(b, Nil{}), Ac.Sees(d, Nil{})), Oc.sees.nil(Fl.Code.len{a, b, d})), False{})
    case Fl.Code.at{+a, +b, +d, +g, +h}:
      inner.last(bs, Fl.Code.at{a, b, d, g, h}, e, js, first(A.T(Ac.Head(Fl.Code.at{a, b, d, g, h}, Nil{})), K.P2(Ac.Sees(g, Nil{}), Ac.Sees(h, Nil{})), Oc.sees.nil(Fl.Code.at{a, b, d, g, h})), False{})
    case Fl.Code.put{+a, +b, +d, +g, +h, +m}:
      inner.last(bs, Fl.Code.put{a, b, d, g, h, m}, e, js, first(A.T(Ac.Head(Fl.Code.put{a, b, d, g, h, m}, Nil{})), K.P2(Ac.Sees(h, Nil{}), Ac.Sees(m, Nil{})), Oc.sees.nil(Fl.Code.put{a, b, d, g, h, m})), False{})

# A frame below
# -------------

def If(b: Bool, X: Data, Y: Data) -> Data:
  match b:
    case True{}:
      X
    case False{}:
      Y

def Alt(-X: Data, -Y: Data) -> Data:
  A.Ex(Bool, b => If(b, X, Y))

# the frames of the step r are above the frames gs
def Above(r: Fl.Step, +gs: Fs()) -> Data:
  match r:
    case Fl.Step.next{Fl.State{_, _, +js}}:
      A.Ex(Fs(), top => {js == On(top, gs) : Fs()})
    case Fl.Step.done{_}:
      Empty
    case Fl.Step.stuck{}:
      Unit
    case Fl.Step.wrong{}:
      Unit

# the step r gives a value to gs
def Gets(+bs: Bs(), +r: Fl.Step, +gs: Fs()) -> Data:
  A.Ex(Fl.Val, v => {r == Fl.Step.ret(bs, v, gs) : Fl.Step})

# the step r gives a value to gs, and then z holds, or it stays above them
def Splits(+bs: Bs(), +z: Bool, +r: Fl.Step, +gs: Fs()) -> Data:
  Alt(K.P2(A.T(z), Gets(bs, r, gs)), Above(r, gs))

def over.splits(t: Fl.Step, +bs: Bs(), +z: Bool, +gs: Fs(), +q: Only(z, t)) -> Splits(bs, z, Over(bs, t, gs), gs):
  match t:
    case Fl.Step.next{Fl.State{+c, +e, +js}}:
      (False{}, (js, {==}))
    case Fl.Step.done{+v}:
      (True{}, (q, (v, {==})))
    case Fl.Step.stuck{}:
      (False{}, Unit{})
    case Fl.Step.wrong{}:
      (False{}, Unit{})

def goes.splits(+bs: Bs(), +c: Fl.Code, +e: Fl.Val, +js: Fs(), +gs: Fs(), h: {Fl.State.step(bs, Fl.State{c, e, On(js, gs)}) == Over(bs, Fl.State.step(bs, Fl.State{c, e, js}), gs) : Fl.Step}) -> Splits(bs, Quits(c, js), Fl.State.step(bs, Fl.State{c, e, On(js, gs)}), gs):
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, On(js, gs)}), Over(bs, Fl.State.step(bs, Fl.State{c, e, js}), gs), h) : Splits(bs, Quits(c, js), _, gs)
  over.splits(Fl.State.step(bs, Fl.State{c, e, js}), bs, Quits(c, js), gs, last(c, bs, e, js))

def last.splits(m: Maybe<&2, Fl.Val>, +bs: Bs(), +gs: Fs()) -> Splits(bs, True{}, Fl.Step.with(m, v => Fl.Step.ret(bs, v, gs)), gs):
  match m:
    case Some{+v}:
      (True{}, ({==}, (v, {==})))
    case None{}:
      (False{}, Unit{})

# FACT
def split(c: Fl.Code, +bs: Bs(), +e: Fl.Val, js: Fs(), +f: Fl.Frame, +fs: Fs()) -> Splits(bs, Quits(c, js), Fl.State.step(bs, Fl.State{c, e, On(js, Con{f, fs})}), Con{f, fs}):
  match c js:
    case Fl.Code.ret{+a} Nil{}:
      last.splits(Fl.Atom.val(e, a), bs, Con{f, fs})
    case Fl.Code.ret{+a} Con{+g, +more}:
      goes.splits(bs, Fl.Code.ret{a}, e, Con{g, more}, Con{f, fs}, step(Fl.Code.ret{a}, bs, e, Con{g, more}, Con{f, fs})(Unit{}))
    case Fl.Code.op{+x0, +x1} +js0:
      goes.splits(bs, Fl.Code.op{x0, x1}, e, js0, Con{f, fs}, step(Fl.Code.op{x0, x1}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.open{+x0, +x1} +js0:
      goes.splits(bs, Fl.Code.open{x0, x1}, e, js0, Con{f, fs}, step(Fl.Code.open{x0, x1}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.split{+x0, +x1, +x2} +js0:
      goes.splits(bs, Fl.Code.split{x0, x1, x2}, e, js0, Con{f, fs}, step(Fl.Code.split{x0, x1, x2}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.unpair{+x0, +x1} +js0:
      goes.splits(bs, Fl.Code.unpair{x0, x1}, e, js0, Con{f, fs}, step(Fl.Code.unpair{x0, x1}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.pair{+x0, +x1, +x2} +js0:
      goes.splits(bs, Fl.Code.pair{x0, x1, x2}, e, js0, Con{f, fs}, step(Fl.Code.pair{x0, x1, x2}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.data{+x0, +x1} +js0:
      goes.splits(bs, Fl.Code.data{x0, x1}, e, js0, Con{f, fs}, step(Fl.Code.data{x0, x1}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.rfl{+x0, +x1} +js0:
      goes.splits(bs, Fl.Code.rfl{x0, x1}, e, js0, Con{f, fs}, step(Fl.Code.rfl{x0, x1}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.mat{+x0, +x1, +x2, +x3} +js0:
      goes.splits(bs, Fl.Code.mat{x0, x1, x2, x3}, e, js0, Con{f, fs}, step(Fl.Code.mat{x0, x1, x2, x3}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.norm{+x0, +x1} +js0:
      goes.splits(bs, Fl.Code.norm{x0, x1}, e, js0, Con{f, fs}, step(Fl.Code.norm{x0, x1}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5} +js0:
      goes.splits(bs, Fl.Code.arm{x0, x1, x2, x3, x4, x5}, e, js0, Con{f, fs}, step(Fl.Code.arm{x0, x1, x2, x3, x4, x5}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.more{+x0, +x1, +x2} +js0:
      goes.splits(bs, Fl.Code.more{x0, x1, x2}, e, js0, Con{f, fs}, step(Fl.Code.more{x0, x1, x2}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.num{+x0, +x1, +x2, +x3} +js0:
      goes.splits(bs, Fl.Code.num{x0, x1, x2, x3}, e, js0, Con{f, fs}, step(Fl.Code.num{x0, x1, x2, x3}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4} +js0:
      goes.splits(bs, Fl.Code.test{x0, x1, x2, x3, x4}, e, js0, Con{f, fs}, step(Fl.Code.test{x0, x1, x2, x3, x4}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.len{+x0, +x1, +x2} +js0:
      goes.splits(bs, Fl.Code.len{x0, x1, x2}, e, js0, Con{f, fs}, step(Fl.Code.len{x0, x1, x2}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4} +js0:
      goes.splits(bs, Fl.Code.at{x0, x1, x2, x3, x4}, e, js0, Con{f, fs}, step(Fl.Code.at{x0, x1, x2, x3, x4}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5} +js0:
      goes.splits(bs, Fl.Code.put{x0, x1, x2, x3, x4, x5}, e, js0, Con{f, fs}, step(Fl.Code.put{x0, x1, x2, x3, x4, x5}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.push{+x0, +x1, +x2} +js0:
      goes.splits(bs, Fl.Code.push{x0, x1, x2}, e, js0, Con{f, fs}, step(Fl.Code.push{x0, x1, x2}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.eval{+x0} +js0:
      goes.splits(bs, Fl.Code.eval{x0}, e, js0, Con{f, fs}, step(Fl.Code.eval{x0}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.app{+x0, +x1, +x2} +js0:
      goes.splits(bs, Fl.Code.app{x0, x1, x2}, e, js0, Con{f, fs}, step(Fl.Code.app{x0, x1, x2}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.apply{+x0, +x1, +x2} +js0:
      goes.splits(bs, Fl.Code.apply{x0, x1, x2}, e, js0, Con{f, fs}, step(Fl.Code.apply{x0, x1, x2}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.jump{+x0, +x1} +js0:
      goes.splits(bs, Fl.Code.jump{x0, x1}, e, js0, Con{f, fs}, step(Fl.Code.jump{x0, x1}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.min{+x0, +x1} +js0:
      goes.splits(bs, Fl.Code.min{x0, x1}, e, js0, Con{f, fs}, step(Fl.Code.min{x0, x1}, bs, e, js0, Con{f, fs})(Unit{}))
    case Fl.Code.stuck{} +js0:
      goes.splits(bs, Fl.Code.stuck{}, e, js0, Con{f, fs}, step(Fl.Code.stuck{}, bs, e, js0, Con{f, fs})(Unit{}))
