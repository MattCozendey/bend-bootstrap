# selection: where a block ends, in a run and in the run of the joined blocks
# ===========================================================================
#
# A block ends with a call (sim_spec.bend: Tail.call). When the new run is at the end of a block, the old one is at the end
# of one that makes the same call.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./sim_spec.bend as Ss

def MC() -> Data:
  Maybe<&2, Ss.Call>

def Bs() -> Data:
  List<&2, Fl.Block>

# the call that ends the block, when s is about to make it
def Step.tail(s: Fl.Step) -> MC():
  match s:
    case Fl.Step.next{u}:
      Ss.Tail.call(u)
    case _:
      None{}

# none of the first j states of the run from t ends a block
def Quiet(j: Nat, +bs: Bs(), t: Fl.Step) -> Data:
  match j t:
    case 1n+m Fl.Step.next{+u}:
      K.P2({Ss.Tail.call(u) == None{} : MC()}, Quiet(m, bs, Fl.State.step(bs, u)))
    case _ _:
      Unit

# after i steps from s and j from t both runs make the same call, or none; and the second one made none before
def Meet(+i: Nat, +as: Bs(), +s: Fl.Step, +j: Nat, +bs: Bs(), +t: Fl.Step) -> Data:
  K.P2(Quiet(j, bs, t), {Step.tail(Fl.State.run(i, as, s)) == Step.tail(Fl.State.run(j, bs, t)) : MC()})

# The same values make the same call
# ----------------------------------

def tail.ret(+e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +v: Fl.Val, x: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, y: {Fl.Atom.val(g, b) == Some{v} : E.Mv()}) ->
  {Ss.Tail.call(Fl.State{Fl.Code.ret{a}, e, F}) == Ss.Tail.call(Fl.State{Fl.Code.ret{b}, g, F}) : MC()}:
  Equal.cong(E.Mv(), MC(), m => Maybe.map(&2, Fl.Val, Ss.Call, w => Ss.Give.call(w, F), m), Fl.Atom.val(e, a), Fl.Atom.val(g, b),
    Equal.trans(E.Mv(), Fl.Atom.val(e, a), Some{v}, Fl.Atom.val(g, b), x, Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, y)))

def tail.eval(+e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +v: Fl.Val, x: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, y: {Fl.Atom.val(g, b) == Some{v} : E.Mv()}) ->
  {Ss.Tail.call(Fl.State{Fl.Code.eval{a}, e, F}) == Ss.Tail.call(Fl.State{Fl.Code.eval{b}, g, F}) : MC()}:
  Equal.cong(E.Mv(), MC(), m => Maybe.map(&2, Fl.Val, Ss.Call, +w => Ss.Eval.call(Fl.Val.is_data(w), w, F), m), Fl.Atom.val(e, a), Fl.Atom.val(g, b),
    Equal.trans(E.Mv(), Fl.Atom.val(e, a), Some{v}, Fl.Atom.val(g, b), x, Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, y)))

def tail.app(+d: Bool, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +v: Fl.Val, x: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, y: {Fl.Atom.val(g, b) == Some{v} : E.Mv()},
  +v2: Fl.Val, x2: {Fl.Atom.val(e, a2) == Some{v2} : E.Mv()}, y2: {Fl.Atom.val(g, b2) == Some{v2} : E.Mv()}) ->
  {Ss.Tail.call(Fl.State{Fl.Code.app{d, a, a2}, e, F}) == Ss.Tail.call(Fl.State{Fl.Code.app{d, b, b2}, g, F}) : MC()}:
  %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, x) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, r => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a2), z => Ss.App.call(d, r, z, F))) == Ss.Tail.call(Fl.State{Fl.Code.app{d, b, b2}, g, F}) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, x2) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.App.call(d, v, z, F)) == Ss.Tail.call(Fl.State{Fl.Code.app{d, b, b2}, g, F}) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, y) : {Ss.App.call(d, v, v2, F) == Maybe.bind(&2, Fl.Val, Ss.Call, _, r => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(g, b2), z => Ss.App.call(d, r, z, F))) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, y2) : {Ss.App.call(d, v, v2, F) == Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.App.call(d, v, z, F)) : MC()}
  {==}

def tail.apply(+d: Bool, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +v: Fl.Val, x: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, y: {Fl.Atom.val(g, b) == Some{v} : E.Mv()},
  +v2: Fl.Val, x2: {Fl.Atom.val(e, a2) == Some{v2} : E.Mv()}, y2: {Fl.Atom.val(g, b2) == Some{v2} : E.Mv()}) ->
  {Ss.Tail.call(Fl.State{Fl.Code.apply{d, a, a2}, e, F}) == Ss.Tail.call(Fl.State{Fl.Code.apply{d, b, b2}, g, F}) : MC()}:
  %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, x) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, r => Maybe.map(&2, Fl.Val, Ss.Call, z => Ss.Call.apply{d, r, z, F}, Fl.Atom.val(e, a2))) == Ss.Tail.call(Fl.State{Fl.Code.apply{d, b, b2}, g, F}) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, x2) : {Maybe.map(&2, Fl.Val, Ss.Call, z => Ss.Call.apply{d, v, z, F}, _) == Ss.Tail.call(Fl.State{Fl.Code.apply{d, b, b2}, g, F}) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, y) : {Some{Ss.Call.apply{d, v, v2, F}} == Maybe.bind(&2, Fl.Val, Ss.Call, _, r => Maybe.map(&2, Fl.Val, Ss.Call, z => Ss.Call.apply{d, r, z, F}, Fl.Atom.val(g, b2))) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, y2) : {Some{Ss.Call.apply{d, v, v2, F}} == Maybe.map(&2, Fl.Val, Ss.Call, z => Ss.Call.apply{d, v, z, F}, _) : MC()}
  {==}

def tail.min(+e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +v: Fl.Val, x: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, y: {Fl.Atom.val(g, b) == Some{v} : E.Mv()},
  +v2: Fl.Val, x2: {Fl.Atom.val(e, a2) == Some{v2} : E.Mv()}, y2: {Fl.Atom.val(g, b2) == Some{v2} : E.Mv()}) ->
  {Ss.Tail.call(Fl.State{Fl.Code.min{a, a2}, e, F}) == Ss.Tail.call(Fl.State{Fl.Code.min{b, b2}, g, F}) : MC()}:
  %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, x) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, r => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a2), z => Ss.Min.call(Fl.Step.min(r, z, Nil{}, Nil{}), F))) == Ss.Tail.call(Fl.State{Fl.Code.min{b, b2}, g, F}) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, x2) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.Min.call(Fl.Step.min(v, z, Nil{}, Nil{}), F)) == Ss.Tail.call(Fl.State{Fl.Code.min{b, b2}, g, F}) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, y) : {Ss.Min.call(Fl.Step.min(v, v2, Nil{}, Nil{}), F) == Maybe.bind(&2, Fl.Val, Ss.Call, _, r => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(g, b2), z => Ss.Min.call(Fl.Step.min(r, z, Nil{}, Nil{}), F))) : MC()}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, y2) : {Ss.Min.call(Fl.Step.min(v, v2, Nil{}, Nil{}), F) == Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.Min.call(Fl.Step.min(v, z, Nil{}, Nil{}), F)) : MC()}
  {==}

def tail.jump(+f: Nt.Fn, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +as: Y.Atms(), +bs: Y.Atms(), +vs: Fl.Val, x: {Fl.Atom.vals(e, as) == Some{vs} : E.Mv()}, y: {Fl.Atom.vals(g, bs) == Some{vs} : E.Mv()}) ->
  {Ss.Tail.call(Fl.State{Fl.Code.jump{f, as}, e, F}) == Ss.Tail.call(Fl.State{Fl.Code.jump{f, bs}, g, F}) : MC()}:
  Equal.cong(E.Mv(), MC(), m => Maybe.map(&2, Fl.Val, Ss.Call, w => Ss.Call.block{f, Fl.Way.run{}, w, F}, m), Fl.Atom.vals(e, as), Fl.Atom.vals(g, bs),
    Equal.trans(E.Mv(), Fl.Atom.vals(e, as), Some{vs}, Fl.Atom.vals(g, bs), x, Equal.sym(E.Mv(), Fl.Atom.vals(g, bs), Some{vs}, y)))

# two states that go the same way and end alike
def tail.like(i: Nat, +bs: Bs(), +u: Fl.State, +u2: Fl.State, +s: {Fl.State.step(bs, u) == Fl.State.step(bs, u2) : Fl.Step}, +l: {Ss.Tail.call(u) == Ss.Tail.call(u2) : MC()}, +m: MC(), e: {Step.tail(Fl.State.run(i, bs, Fl.Step.next{u})) == m : MC()}) ->
  {Step.tail(Fl.State.run(i, bs, Fl.Step.next{u2})) == m : MC()}:
  match i:
    case 0n:
      %l : {_ == m : MC()}
      e
    case 1n+n:
      %s : {Step.tail(Fl.State.run(n, bs, _)) == m : MC()}
      e
