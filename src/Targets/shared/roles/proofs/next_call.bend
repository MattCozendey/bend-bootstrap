# Which call follows a call of the runtime
# ========================================
#
# Between two blocks the runtime evaluates a value (eval) and calls a function (apply, call). Here it is said which call follows, for
# any blocks: so it holds for a role and for its source program at once. Either both calls make the same step (Pass), or the
# first one makes one step more, to a state that evaluates a value (Step).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/sim_rkit.bend as Rk
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def Bs() -> Data:
  List<&2, Fl.Block>

def Fms() -> Data:
  List<&2, Fl.Frame>

type Then is Data:
  # the call d does the same
  Then.pass{d: Ss.Call}
  # one step to the state that evaluates v on the frames fs
  Then.eval{v: Fl.Val, fs: List<&2, Fl.Frame>}
  # a block, or the program is stuck or wrong
  Then.none{}

def Pair.then(dead: Bool, q: Bk.Quan, a: Fl.Val, b: Fl.Val, fs: Fms()) -> Then:
  match dead:
    case True{}:
      Then.eval{b, Con{Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}}, fs}}
    case False{}:
      Then.eval{a, Con{Fl.Frame{Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}}, fs}}

def Two.then(t: Maybe<&2, Fl.Two>, v: Fl.Val, fs: Fms()) -> Then:
  match t:
    case Some{Fl.Two{+q, a, b}}:
      Pair.then(Cd.Quan.is_dead(q), q, a, b, fs)
    case None{}:
      Then.pass{Ss.Give.call(v, fs)}

# a value that is Data goes to the frames, and a thunk is entered; else its pair is evaluated
def Not.then(v: Fl.Val, fs: Fms()) -> Then:
  match v:
    case Fl.Val.exp{f, vs}:
      Then.pass{Ss.Call.block{f, Fl.Way.exp{}, vs, fs}}
    case +v0:
      Two.then(Fl.Val.two(v0), v0, fs)

def App.then(d: Bool, f: Fl.Val, x: Fl.Val, fs: Fms()) -> Then:
  match f:
    case Fl.Val.fun{g, vs}:
      Then.pass{Ss.Call.block{g, Fl.Way.fun{d}, Fl.Val.con{x, vs}, fs}}
    case _:
      Then.none{}

def Apply.then(dead: Bool, t: Bool, f: Fl.Val, x: Fl.Val, fs: Fms()) -> Then:
  match dead t:
    case True{} _:
      App.then(True{}, f, x, fs)
    case False{} False{}:
      App.then(False{}, f, x, fs)
    case False{} True{}:
      Then.eval{x, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{f, Fl.Val.nil{}}}, fs}}

def List.then(+t: Bool, f: Fl.Val, xs: Fl.Val, fs: Fms()) -> Then:
  match xs:
    case Fl.Val.nil{}:
      Then.pass{Ss.Give.call(f, fs)}
    case Fl.Val.con{Fl.Val.lab{q}, Fl.Val.con{x, rest}}:
      Then.pass{Ss.Call.call{t, q, f, x, Fl.Step.apply.rest(t, rest, fs)}}
    case _:
      Then.none{}

def Eval.then(data: Bool, +v: Fl.Val, fs: Fms()) -> Then:
  match data:
    case True{}:
      Then.pass{Ss.Give.call(v, fs)}
    case False{}:
      Not.then(v, fs)

def Call.then(c: Ss.Call) -> Then:
  match c:
    case Ss.Call.eval{+v, fs}:
      Eval.then(Fl.Val.is_data(v), v, fs)
    case Ss.Call.apply{t, f, xs, fs}:
      List.then(t, f, xs, fs)
    case Ss.Call.call{t, q, f, x, fs}:
      Apply.then(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, fs)
    case _:
      Then.none{}

# what t says of the step s, in the blocks bs
def Is.then(+bs: Bs(), t: Then, +s: Fl.Step) -> Data:
  match t:
    case Then.pass{+d}:
      {s == Ss.Call.step(bs, d) : Fl.Step}
    case Then.eval{+v, +fs}:
      {s == Fl.Step.next{Rk.Eval.state(v, fs)} : Fl.Step}
    case Then.none{}:
      Unit

def pair.then(z: Bool, +bs: Bs(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Fms()) -> Is.then(bs, Pair.then(z, q, a, b, fs), Fl.Step.eval.pair(z, q, a, b, fs)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def two.then(t: Maybe<&2, Fl.Two>, +bs: Bs(), +v: Fl.Val, +fs: Fms()) -> Is.then(bs, Two.then(t, v, fs), Fl.Step.eval.two(bs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair.then(Cd.Quan.is_dead(q), bs, q, a, b, fs)
    case None{}:
      Rk.give.step(bs, v, fs)

def not.then(v: Fl.Val, +bs: Bs(), +fs: Fms()) -> Is.then(bs, Not.then(v, fs), Fl.Step.eval.if(False{}, bs, v, fs)):
  match v:
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.lab{+a}:
      two.then(Fl.Val.two(Fl.Val.lab{a}), bs, Fl.Val.lab{a}, fs)
    case Fl.Val.rfl{}:
      two.then(Fl.Val.two(Fl.Val.rfl{}), bs, Fl.Val.rfl{}, fs)
    case Fl.Val.opq{}:
      two.then(Fl.Val.two(Fl.Val.opq{}), bs, Fl.Val.opq{}, fs)
    case Fl.Val.tup{+a, +b, +c}:
      two.then(Fl.Val.two(Fl.Val.tup{a, b, c}), bs, Fl.Val.tup{a, b, c}, fs)
    case Fl.Val.ctor{+a, +b}:
      two.then(Fl.Val.two(Fl.Val.ctor{a, b}), bs, Fl.Val.ctor{a, b}, fs)
    case Fl.Val.nat{+a}:
      two.then(Fl.Val.two(Fl.Val.nat{a}), bs, Fl.Val.nat{a}, fs)
    case Fl.Val.u32{+a}:
      two.then(Fl.Val.two(Fl.Val.u32{a}), bs, Fl.Val.u32{a}, fs)
    case Fl.Val.word{+a, +b}:
      two.then(Fl.Val.two(Fl.Val.word{a, b}), bs, Fl.Val.word{a, b}, fs)
    case Fl.Val.odd{+a}:
      two.then(Fl.Val.two(Fl.Val.odd{a}), bs, Fl.Val.odd{a}, fs)
    case Fl.Val.fun{+a, +b}:
      two.then(Fl.Val.two(Fl.Val.fun{a, b}), bs, Fl.Val.fun{a, b}, fs)
    case Fl.Val.nil{}:
      two.then(Fl.Val.two(Fl.Val.nil{}), bs, Fl.Val.nil{}, fs)
    case Fl.Val.con{+a, +b}:
      two.then(Fl.Val.two(Fl.Val.con{a, b}), bs, Fl.Val.con{a, b}, fs)

def eval.then(z: Bool, +bs: Bs(), +v: Fl.Val, +fs: Fms()) -> Is.then(bs, Eval.then(z, v, fs), Fl.Step.eval.if(z, bs, v, fs)):
  match z:
    case True{}:
      Rk.give.step(bs, v, fs)
    case False{}:
      not.then(v, bs, fs)

def app.then(f: Fl.Val, +bs: Bs(), +d: Bool, +x: Fl.Val, +fs: Fms()) -> Is.then(bs, App.then(d, f, x, fs), Fl.Step.app(bs, d, f, x, fs)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      {==}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def apply.then(z: Bool, t: Bool, +bs: Bs(), +f: Fl.Val, +x: Fl.Val, +fs: Fms()) -> Is.then(bs, Apply.then(z, t, f, x, fs), Fl.Step.apply.if(z, t, bs, f, x, fs)):
  match z t:
    case True{} True{}:
      app.then(f, bs, True{}, x, fs)
    case True{} False{}:
      app.then(f, bs, True{}, x, fs)
    case False{} False{}:
      app.then(f, bs, False{}, x, fs)
    case False{} True{}:
      {==}

def lab.then(y: Fl.Val, +bs: Bs(), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +fs: Fms()) -> Is.then(bs, List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs), Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs)):
  match y:
    case Fl.Val.con{+x, +rest}:
      {==}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def con.then(a: Fl.Val, +bs: Bs(), +t: Bool, +f: Fl.Val, +y: Fl.Val, +fs: Fms()) -> Is.then(bs, List.then(t, f, Fl.Val.con{a, y}, fs), Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, fs)):
  match a:
    case Fl.Val.lab{+q}:
      lab.then(y, bs, t, f, q, fs)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def list.then(xs: Fl.Val, +bs: Bs(), +t: Bool, +f: Fl.Val, +fs: Fms()) -> Is.then(bs, List.then(t, f, xs, fs), Fl.Step.apply(bs, t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      Rk.give.step(bs, f, fs)
    case Fl.Val.con{+a, +y}:
      con.then(a, bs, t, f, y, fs)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

# LAW: Call.then says what follows the call c, whatever the blocks are
def the_next_call(+bs: Bs(), c: Ss.Call) -> Is.then(bs, Call.then(c), Ss.Call.step(bs, c)):
  match c:
    case Ss.Call.eval{+v, +fs}:
      eval.then(Fl.Val.is_data(v), bs, v, fs)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      list.then(xs, bs, t, f, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      apply.then(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, fs)
    case Ss.Call.done{+v}:
      Unit{}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Unit{}

# LAW: the state that evaluates v is the end of a block, and calls Eval.call
def the_tail_of_eval(+v: Fl.Val, +fs: Fms()) -> {Ss.Tail.call(Rk.Eval.state(v, fs)) == Some{Ss.Eval.call(Fl.Val.is_data(v), v, fs)} : Ta.MC()}:
  {==}
