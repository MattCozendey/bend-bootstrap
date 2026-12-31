# From one call of a role to the next one, with the source program
# ================================================================
#
# A role is at the call c on the frames fs, and its source program at c on its own frames gs. The law round (sim_round.bend) says
# which call d the role makes next. Here the source program comes to d too, on gs: for blocks, eval, apply and call in one statement.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/lanes_frames.bend as Fr
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_rkit.bend as Rk
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../Wasm/tuning.bend as Tune
import ./joined_call.bend as J
import ./more_run.bend as M
import ./next_call.bend as Nx
import ./role_call.bend as Rc
import ./value_joined.bend as Vj

# Frames below a call of the runtime
# ----------------------------------

def Then.over(t: Th.Then, +fs: M.Fs()) -> Th.Then:
  match t:
    case Th.Then.pass{d}:
      Th.Then.pass{L.Call.over(d, fs)}
    case Th.Then.eval{v, js}:
      Th.Then.eval{v, Fr.On(js, fs)}
    case Th.Then.none{}:
      Th.Then.none{}

def give.then(+v: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.Then.pass{Ss.Give.call(v, Fr.On(js, fs))} == Th.Then.pass{L.Call.over(Ss.Give.call(v, js), fs)} : Th.Then}:
  Equal.cong(Ss.Call, Th.Then, x => Th.Then.pass{x}, Ss.Give.call(v, Fr.On(js, fs)), L.Call.over(Ss.Give.call(v, js), fs), Lp.give.over(v, js, fs))

def pair.over(z: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.Pair.then(z, q, a, b, Fr.On(js, fs)) == Then.over(Th.Pair.then(z, q, a, b, js), fs) : Th.Then}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def two.over(t: Maybe<&2, Fl.Two>, +v: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.Two.then(t, v, Fr.On(js, fs)) == Then.over(Th.Two.then(t, v, js), fs) : Th.Then}:
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair.over(Cd.Quan.is_dead(q), q, a, b, js, fs)
    case None{}:
      give.then(v, js, fs)

def not.over(v: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.Not.then(v, Fr.On(js, fs)) == Then.over(Th.Not.then(v, js), fs) : Th.Then}:
  match v:
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.lab{+a}:
      two.over(Fl.Val.two(Fl.Val.lab{a}), Fl.Val.lab{a}, js, fs)
    case Fl.Val.rfl{}:
      two.over(Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, js, fs)
    case Fl.Val.opq{}:
      two.over(Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, js, fs)
    case Fl.Val.tup{+a, +b, +c}:
      two.over(Fl.Val.two(Fl.Val.tup{a, b, c}), Fl.Val.tup{a, b, c}, js, fs)
    case Fl.Val.ctor{+a, +b}:
      two.over(Fl.Val.two(Fl.Val.ctor{a, b}), Fl.Val.ctor{a, b}, js, fs)
    case Fl.Val.nat{+a}:
      two.over(Fl.Val.two(Fl.Val.nat{a}), Fl.Val.nat{a}, js, fs)
    case Fl.Val.u32{+a}:
      two.over(Fl.Val.two(Fl.Val.u32{a}), Fl.Val.u32{a}, js, fs)
    case Fl.Val.word{+a, +b}:
      two.over(Fl.Val.two(Fl.Val.word{a, b}), Fl.Val.word{a, b}, js, fs)
    case Fl.Val.odd{+a}:
      two.over(Fl.Val.two(Fl.Val.odd{a}), Fl.Val.odd{a}, js, fs)
    case Fl.Val.fun{+a, +b}:
      two.over(Fl.Val.two(Fl.Val.fun{a, b}), Fl.Val.fun{a, b}, js, fs)
    case Fl.Val.nil{}:
      two.over(Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, js, fs)
    case Fl.Val.con{+a, +b}:
      two.over(Fl.Val.two(Fl.Val.con{a, b}), Fl.Val.con{a, b}, js, fs)

def eval.over(z: Bool, +v: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.Eval.then(z, v, Fr.On(js, fs)) == Then.over(Th.Eval.then(z, v, js), fs) : Th.Then}:
  match z:
    case True{}:
      give.then(v, js, fs)
    case False{}:
      not.over(v, js, fs)

def app.over(f: Fl.Val, +d: Bool, +x: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.App.then(d, f, x, Fr.On(js, fs)) == Then.over(Th.App.then(d, f, x, js), fs) : Th.Then}:
  match f:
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
    case Fl.Val.con{_, _}:
      {==}

def apply.over(z: Bool, t: Bool, +f: Fl.Val, +x: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.Apply.then(z, t, f, x, Fr.On(js, fs)) == Then.over(Th.Apply.then(z, t, f, x, js), fs) : Th.Then}:
  match z t:
    case True{} True{}:
      app.over(f, True{}, x, js, fs)
    case True{} False{}:
      app.over(f, True{}, x, js, fs)
    case False{} False{}:
      app.over(f, False{}, x, js, fs)
    case False{} True{}:
      {==}

def rest.over(xs: Fl.Val, +t: Bool, +js: M.Fs(), +fs: M.Fs()) -> {Fl.Step.apply.rest(t, xs, Fr.On(js, fs)) == Fr.On(Fl.Step.apply.rest(t, xs, js), fs) : M.Fs()}:
  match xs:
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
    case Fl.Val.con{_, _}:
      {==}

def lab.over(y: Fl.Val, +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +js: M.Fs(), +fs: M.Fs()) -> {Th.List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, y}, Fr.On(js, fs)) == Then.over(Th.List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, y}, js), fs) : Th.Then}:
  match y:
    case Fl.Val.con{+x, +rest}:
      Equal.cong(M.Fs(), Th.Then, z => Th.Then.pass{Ss.Call.call{t, q, f, x, z}}, Fl.Step.apply.rest(t, rest, Fr.On(js, fs)), Fr.On(Fl.Step.apply.rest(t, rest, js), fs), rest.over(rest, t, js, fs))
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

def con.over(a: Fl.Val, +t: Bool, +f: Fl.Val, +y: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.List.then(t, f, Fl.Val.con{a, y}, Fr.On(js, fs)) == Then.over(Th.List.then(t, f, Fl.Val.con{a, y}, js), fs) : Th.Then}:
  match a:
    case Fl.Val.lab{+q}:
      lab.over(y, t, f, q, js, fs)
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

def list.over(xs: Fl.Val, +t: Bool, +f: Fl.Val, +js: M.Fs(), +fs: M.Fs()) -> {Th.List.then(t, f, xs, Fr.On(js, fs)) == Then.over(Th.List.then(t, f, xs, js), fs) : Th.Then}:
  match xs:
    case Fl.Val.nil{}:
      give.then(f, js, fs)
    case Fl.Val.con{+a, +y}:
      con.over(a, t, f, y, js, fs)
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

def done.over(+v: Fl.Val, fs: M.Fs()) -> {Th.Call.then(Ss.Give.call(v, fs)) == Th.Then.none{} : Th.Then}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

# what follows a call does not look at the frames below it
def then.over(c: Ss.Call, +fs: M.Fs()) -> {Th.Call.then(L.Call.over(c, fs)) == Then.over(Th.Call.then(c), fs) : Th.Then}:
  match c:
    case Ss.Call.done{+v}:
      done.over(v, fs)
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{+v, +js}:
      eval.over(Fl.Val.is_data(v), v, js, fs)
    case Ss.Call.apply{+t, +f, +xs, +js}:
      list.over(xs, t, f, js, fs)
    case Ss.Call.call{+t, +q, +f, +x, +js}:
      apply.over(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, js, fs)

# What the source program does
# ----------------------------

# the program comes from s to the call d after 1+m steps, and the last one of them is a real one
def Comes(+bs: M.Bs(), +s: Fl.Step, +d: Ss.Call) -> Data:
  J.Ex(Nat, m => J.Ex(Fl.State, u => K.P2({Fl.State.run(m, bs, s) == Fl.Step.next{u} : Fl.Step}, {Fl.State.run(1n+m, bs, s) == Ss.Call.step(bs, d) : Fl.Step})))

# d is the call d0 on the frames fs, and the source program p comes from c to d0 on its frames gs; or it is wrong
def Follows(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs()) -> Data:
  Either<&2, &2, Vj.Wrong(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs))),
    J.Ex(Ss.Call, +d0 => K.P2({d == L.Call.over(d0, fs) : Ss.Call}, Comes(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), L.Call.over(d0, gs))))>

def source.follows(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), h: Rc.Source(p, c, d, fs, gs)) -> Follows(p, c, d, fs, gs):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+d0, Tuple{+e, Tuple{+m, Tuple{+u, Tuple{+g, Tuple{_, +w}}}}}}}:
      Inr{(d0, (e, (m, (u, (g, w)))))}

# d is the call d0 on the frames fs, and the source program p does the same step from c and from d0 on its frames gs
def Passes(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs()) -> Data:
  J.Ex(Ss.Call, +d0 => K.P2({d == L.Call.over(d0, fs) : Ss.Call}, {Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)) == Ss.Call.step(Js.Raw(p), L.Call.over(d0, gs)) : Fl.Step}))

# The call goes over into the next one
# ------------------------------------

def Is.pass(t: Th.Then) -> Data:
  match t:
    case Th.Then.pass{_}:
      Unit
    case _:
      Empty

def no.pass(-d: Ss.Call, e: {Th.Then.none{} == Th.Then.pass{d} : Th.Then}) -> Empty:
  %Equal.sym(Th.Then, Th.Then.none{}, Th.Then.pass{d}, e) : Is.pass(_)
  Unit{}

def not.pass(-v: Fl.Val, -fs: M.Fs(), -d: Ss.Call, e: {Th.Then.eval{v, fs} == Th.Then.pass{d} : Th.Then}) -> Empty:
  %Equal.sym(Th.Then, Th.Then.eval{v, fs}, Th.Then.pass{d}, e) : Is.pass(_)
  Unit{}

def Pass.of(t: Th.Then, d: Ss.Call) -> Ss.Call:
  match t:
    case Th.Then.pass{e}:
      e
    case _:
      d

# a call that goes over does the same step in any blocks
def pass.step(+bs: M.Bs(), c: Ss.Call, +d: Ss.Call, +e: {Th.Call.then(c) == Th.Then.pass{d} : Th.Then}) -> {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}:
  match c:
    case Ss.Call.done{+v}:
      Empty.absurd({Fl.Step.done{v} == Ss.Call.step(bs, d) : Fl.Step}, no.pass(d, e))
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Empty.absurd({Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}) == Ss.Call.step(bs, d) : Fl.Step}, no.pass(d, e))
    case Ss.Call.eval{+v, +fs}:
      (%e : Nx.Is.then(bs, _, Ss.Call.step(bs, Ss.Call.eval{v, fs})); Nx.the_next_call(bs, Ss.Call.eval{v, fs}))
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      (%e : Nx.Is.then(bs, _, Ss.Call.step(bs, Ss.Call.apply{t, f, xs, fs})); Nx.the_next_call(bs, Ss.Call.apply{t, f, xs, fs}))
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      (%e : Nx.Is.then(bs, _, Ss.Call.step(bs, Ss.Call.call{t, q, f, x, fs})); Nx.the_next_call(bs, Ss.Call.call{t, q, f, x, fs}))

def over.pass(t: Th.Then, +p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +q: {Th.Call.then(c) == t : Th.Then}, +e: {Then.over(t, fs) == Th.Then.pass{d} : Th.Then}) -> Passes(p, c, d, fs, gs):
  match t:
    case Th.Then.pass{+d0}:
      (d0, (Equal.sym(Ss.Call, L.Call.over(d0, fs), d, Equal.cong(Th.Then, Ss.Call, z => Pass.of(z, d), Th.Then.pass{L.Call.over(d0, fs)}, Th.Then.pass{d}, e)),
        pass.step(Js.Raw(p), L.Call.over(c, gs), L.Call.over(d0, gs),
          Equal.trans(Th.Then, Th.Call.then(L.Call.over(c, gs)), Then.over(Th.Call.then(c), gs), Then.over(Th.Then.pass{d0}, gs), then.over(c, gs), Equal.cong(Th.Then, Th.Then, z => Then.over(z, gs), Th.Call.then(c), Th.Then.pass{d0}, q)))))
    case Th.Then.eval{+v, +js}:
      Empty.absurd(Passes(p, c, d, fs, gs), not.pass(v, Fr.On(js, fs), d, e))
    case Th.Then.none{}:
      Empty.absurd(Passes(p, c, d, fs, gs), no.pass(d, e))

# the value and the frames of an eval
def Eval.val(c: Ss.Call, v: Fl.Val) -> Fl.Val:
  match c:
    case Ss.Call.eval{u, _}:
      u
    case _:
      v

def Is.eval(c: Ss.Call) -> Data:
  match c:
    case Ss.Call.eval{_, _}:
      Unit
    case _:
      Empty

def no.eval(-G: Type, +c: Ss.Call, +v: Fl.Val, +fs: M.Fs(), e: {c == Ss.Call.eval{v, fs} : Ss.Call}, h: Is.eval(c) -> Empty) -> G:
  Empty.absurd(G, h((%Equal.sym(Ss.Call, c, Ss.Call.eval{v, fs}, e) : Is.eval(_); Unit{})))

def give.eval(+v: Fl.Val, fs: M.Fs(), h: Is.eval(Ss.Give.call(v, fs))) -> Empty:
  match fs:
    case Nil{}:
      h
    case Con{Fl.Frame{_, _}, _}:
      h

def ctor.step(+bs: M.Bs(), +k: List<&2, Word(8n)>, +vs: Fl.Val, +fs: M.Fs(), +a: {Fl.Val.is_data(Fl.Val.ctor{k, vs}) == False{} : Bool}, +b: {Fl.Val.is_data(Th.Pair.val(k, vs)) == False{} : Bool}) ->
  {Ss.Call.step(bs, Ss.Call.eval{Fl.Val.ctor{k, vs}, fs}) == Ss.Call.step(bs, Ss.Call.eval{Th.Pair.val(k, vs), fs}) : Fl.Step}:
  %Equal.sym(Bool, Fl.Val.is_data(Fl.Val.ctor{k, vs}), False{}, a) : {Fl.Step.eval.if(_, bs, Fl.Val.ctor{k, vs}, fs) == Ss.Call.step(bs, Ss.Call.eval{Th.Pair.val(k, vs), fs}) : Fl.Step}
  %Equal.sym(Bool, Fl.Val.is_data(Th.Pair.val(k, vs)), False{}, b) : {Fl.Step.eval.if(False{}, bs, Fl.Val.ctor{k, vs}, fs) == Fl.Step.eval.if(_, bs, Th.Pair.val(k, vs), fs) : Fl.Step}
  {==}

def ctor.goes(c: Ss.Call, +p: Fs.Prog, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +k: List<&2, Word(8n)>, +vs: Fl.Val, +ks: M.Fs(), +e: {L.Call.over(c, fs) == Ss.Call.eval{Fl.Val.ctor{k, vs}, ks} : Ss.Call}, +g: {d == Ss.Call.eval{Th.Pair.val(k, vs), ks} : Ss.Call},
  +a: {Fl.Val.is_data(Fl.Val.ctor{k, vs}) == False{} : Bool}, +b: {Fl.Val.is_data(Th.Pair.val(k, vs)) == False{} : Bool}) -> Passes(p, c, d, fs, gs):
  match c:
    case Ss.Call.eval{+v, +js}:
      +ev = {Equal.cong(Ss.Call, Fl.Val, z => Eval.val(z, v), Ss.Call.eval{v, Fr.On(js, fs)}, Ss.Call.eval{Fl.Val.ctor{k, vs}, ks}, e) : {v == Fl.Val.ctor{k, vs} : Fl.Val}}
      +ef = {Equal.cong(Ss.Call, M.Fs(), z => L.Call.frames(z), Ss.Call.eval{v, Fr.On(js, fs)}, Ss.Call.eval{Fl.Val.ctor{k, vs}, ks}, e) : {Fr.On(js, fs) == ks : M.Fs()}}
      (Ss.Call.eval{Th.Pair.val(k, vs), js}, ((%Equal.sym(M.Fs(), Fr.On(js, fs), ks, ef) : {d == Ss.Call.eval{Th.Pair.val(k, vs), _} : Ss.Call}; g),
        (%Equal.sym(Fl.Val, v, Fl.Val.ctor{k, vs}, ev) : {Ss.Call.step(Js.Raw(p), Ss.Call.eval{_, Fr.On(js, gs)}) == Ss.Call.step(Js.Raw(p), Ss.Call.eval{Th.Pair.val(k, vs), Fr.On(js, gs)}) : Fl.Step}; ctor.step(Js.Raw(p), k, vs, Fr.On(js, gs), a, b))))
    case Ss.Call.done{+v}:
      no.eval(Passes(p, Ss.Call.done{v}, d, fs, gs), Ss.Give.call(v, fs), Fl.Val.ctor{k, vs}, ks, e, h => give.eval(v, fs, h))
    case Ss.Call.block{+f, +w, +xs, +js}:
      no.eval(Passes(p, Ss.Call.block{f, w, xs, js}, d, fs, gs), Ss.Call.block{f, w, xs, Fr.On(js, fs)}, Fl.Val.ctor{k, vs}, ks, e, h => h)
    case Ss.Call.apply{+t, +f, +xs, +js}:
      no.eval(Passes(p, Ss.Call.apply{t, f, xs, js}, d, fs, gs), Ss.Call.apply{t, f, xs, Fr.On(js, fs)}, Fl.Val.ctor{k, vs}, ks, e, h => h)
    case Ss.Call.call{+t, +q, +f, +x, +js}:
      no.eval(Passes(p, Ss.Call.call{t, q, f, x, js}, d, fs, gs), Ss.Call.call{t, q, f, x, Fr.On(js, fs)}, Fl.Val.ctor{k, vs}, ks, e, h => h)

# LAW: the call c on the frames fs goes over into d (Round.pass). Then so it does in the source program, on its frames gs
def passes(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), h: Th.Goes.over(L.Call.over(c, fs), d)) -> Passes(p, c, d, fs, gs):
  match h:
    case Inl{+e}:
      over.pass(Th.Call.then(c), p, c, d, fs, gs, {==}, Equal.trans(Th.Then, Then.over(Th.Call.then(c), fs), Th.Call.then(L.Call.over(c, fs)), Th.Then.pass{d}, Equal.sym(Th.Then, Th.Call.then(L.Call.over(c, fs)), Then.over(Th.Call.then(c), fs), then.over(c, fs)), e))
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+ks, Tuple{+e, Tuple{+g, Tuple{+a, +b}}}}}}}:
      ctor.goes(c, p, d, fs, gs, k, vs, ks, e, g, a, b)

# Some steps to the next call
# ---------------------------

# the state after i steps, on both frames
def State.on(+bs: M.Bs(), +i: Nat, +c: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +k: Fl.Code, +e: Fl.Val, +hs: M.Fs()) -> Data:
  J.Ex(M.Fs(), js => K.P2({hs == Fr.On(js, fs) : M.Fs()}, {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, gs))) == Fl.Step.next{Fl.State{k, e, Fr.On(js, gs)}} : Fl.Step}))

def state.con(+bs: M.Bs(), +i: Nat, +c: Ss.Call, +f: Fl.Frame, +fs: M.Fs(), +g: Fl.Frame, +gs: M.Fs(), +k: Fl.Code, +e: Fl.Val, +hs: M.Fs(), +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})), Con{f, fs}),
  +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == Fl.Step.next{Fl.State{k, e, hs}} : Fl.Step}, w: P.Over(hs, Con{f, fs})) -> State.on(bs, i, c, Con{f, fs}, Con{g, gs}, k, e, hs):
  (+ks, +o) = w
  +z = Lp.starts.out(bs, c, Lp.starts(bs, c))
  +sf = {Lp.starts.at(bs, c, Lp.starts(bs, c), f, fs) : {Ss.Call.step(bs, L.Call.over(c, Con{f, fs})) == Ex.Out.step(bs, z, f, fs) : Fl.Step}}
  +sg = {Lp.starts.at(bs, c, Lp.starts(bs, c), g, gs) : {Ss.Call.step(bs, L.Call.over(c, Con{g, gs})) == Ex.Out.step(bs, z, g, gs) : Fl.Step}}
  +q2 = {(%o : {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == Fl.Step.next{Fl.State{k, e, _}} : Fl.Step}; q) : {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == P.At(k, e, ks, Con{f, fs}) : Fl.Step}}
  (ks, (o, (%Equal.sym(Fl.Step, Ss.Call.step(bs, L.Call.over(c, Con{g, gs})), Ex.Out.step(bs, z, g, gs), sg) : {Fl.State.run(i, bs, _) == P.At(k, e, ks, Con{g, gs}) : Fl.Step};
    Lp.all(i, bs, z, k, e, ks, f, fs, (%sf : Ss.Above(i, bs, _, Con{f, fs}); a), (%sf : {Fl.State.run(i, bs, _) == P.At(k, e, ks, Con{f, fs}) : Fl.Step}; q2), g, gs))))

def state.on(+bs: M.Bs(), +i: Nat, +c: Ss.Call, fs: M.Fs(), gs: M.Fs(), +n: {L.Frames.is_none(gs) == L.Frames.is_none(fs) : Bool}, +k: Fl.Code, +e: Fl.Val, +hs: M.Fs(), +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, fs)), fs),
  +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, fs))) == Fl.Step.next{Fl.State{k, e, hs}} : Fl.Step}) -> State.on(bs, i, c, fs, gs, k, e, hs):
  match fs gs:
    case Nil{} Nil{}:
      +z = {Equal.sym(M.Fs(), Fr.On(hs, Nil{}), hs, Fr.on.nil(hs)) : {hs == Fr.On(hs, Nil{}) : M.Fs()}}
      (hs, (z, (%z : {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Nil{}))) == Fl.Step.next{Fl.State{k, e, _}} : Fl.Step}; q)))
    case Con{+f, +fs0} Con{+g, +gs0}:
      state.con(bs, i, c, f, fs0, g, gs0, k, e, hs, a, q, P.above.frames(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs0})), k, e, hs, Con{f, fs0}, q, a))
    case Nil{} Con{+g, +gs0}:
      K.ff(State.on(bs, i, c, Nil{}, Con{g, gs0}, k, e, hs), n)
    case Con{+f, +fs0} Nil{}:
      K.ft(State.on(bs, i, c, Con{f, fs0}, Nil{}, k, e, hs), n)

def eval.does(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +v: Fl.Val, +js: M.Fs(), +e: {d == Ss.Call.eval{v, Fr.On(js, fs)} : Ss.Call},
  h: J.Does(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Ss.Eval.call(Fl.Val.is_data(v), v, Fr.On(js, gs)))) -> Follows(p, c, d, fs, gs):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+m, Tuple{+u, Tuple{+g, Tuple{_, +r}}}}}:
      Inr{(Ss.Call.eval{v, js}, (e, (m, (u, (g, (%Equal.sym(Fl.Step, Fl.Step.eval(Js.Raw(p), v, Fr.On(js, gs)), Ss.Call.step(Js.Raw(p), Ss.Eval.call(Fl.Val.is_data(v), v, Fr.On(js, gs))), Rk.eval.step(Js.Raw(p), v, Fr.On(js, gs))) :
        {Fl.State.run(1n+m, Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs))) == _ : Fl.Step}; r))))))}

def eval.wrong(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), h: Vj.Else(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Fl.Step.wrong{})) -> Follows(p, c, d, fs, gs):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{w}:
      Inl{w}

def eval.less(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +v: Fl.Val, +js: M.Fs(), +e: {d == Ss.Call.eval{v, Fr.On(js, fs)} : Ss.Call},
  h: Rc.Less(Js.New(~limits, p), i, L.Call.over(c, gs), Ss.Eval.call(Fl.Val.is_data(v), v, Fr.On(js, gs)))) -> Follows(p, c, d, fs, gs):
  match h:
    case Inl{w}:
      eval.wrong(p, c, d, fs, gs, Vj.new.raw(~limits, p, Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Ss.Call.step(Js.Mid(~limits, p), L.Call.over(c, gs)), Ss.Call.step(Js.New(~limits, p), L.Call.over(c, gs)), Fl.Step.wrong{}, {==},
        J.same.call(~limits, p, ok, L.Call.over(c, gs)), w))
    case Inr{w}:
      eval.does(p, c, d, fs, gs, v, js, e, J.comes.does(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Ss.Eval.call(Fl.Val.is_data(v), v, Fr.On(js, gs)), J.both(~limits, p, ok, L.Call.over(c, gs), Ss.Eval.call(Fl.Val.is_data(v), v, Fr.On(js, gs)), i, w)))

def eval.on(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Rc.Has(Js.New(~limits, p), bs), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +v: Fl.Val, +hs: M.Fs(), +e: {d == Ss.Call.eval{v, hs} : Ss.Call},
  h: State.on(bs, i, c, fs, gs, Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, hs)) -> Follows(p, c, d, fs, gs):
  match h:
    case Tuple{+js, Tuple{+o, +q}}:
      eval.less(~limits, p, ok, i, c, d, fs, gs, v, js, (%o : {d == Ss.Call.eval{v, _} : Ss.Call}; e), Rc.less(i, Js.New(~limits, p), bs, has, L.Call.over(c, gs), Ss.Eval.call(Fl.Val.is_data(v), v, Fr.On(js, gs)),
        (%Equal.sym(Fl.Step, Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, gs))), Fl.Step.next{Rk.Eval.state(v, Fr.On(js, gs))}, q) : {Ta.Step.tail(_) == Some{Ss.Eval.call(Fl.Val.is_data(v), v, Fr.On(js, gs))} : Ta.MC()}; {==})))

# LAW: the role comes in i steps from c on the frames fs to the state s, which calls d (Round.next), and does not touch fs. Then the source program
# comes from c on its frames gs to the same call on gs, or it is wrong
def next.follows(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Rc.Has(Js.New(~limits, p), bs), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +n: {L.Frames.is_none(gs) == L.Frames.is_none(fs) : Bool}, +s: Fl.State,
  +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, fs)), fs), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, fs))) == Fl.Step.next{s} : Fl.Step}, h: Th.Ends.in(s, d)) -> Follows(p, c, d, fs, gs):
  match h:
    case Inl{+t}:
      source.follows(p, c, d, fs, gs, Rc.the_source_does_it_too(~limits, p, ok, bs, has, i, c, d, fs, gs, n, s, a, q, t))
    case Inr{Tuple{+v, Tuple{+hs, Tuple{+e, +g}}}}:
      eval.on(~limits, p, ok, bs, has, i, c, d, fs, gs, v, hs, g, state.on(bs, i, c, fs, gs, n, Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, hs, a,
        (%e : {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, fs))) == Fl.Step.next{_} : Fl.Step}; q)))

# Where the path stays
# --------------------

# the role comes in some steps from c on the frames fs to a state that calls d
def Steps(+bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs()) -> Data:
  J.Ex(Nat, +i => J.Ex(Fl.State, +s => K.P2(Ss.Path(i, bs, Ss.Call.step(bs, L.Call.over(c, fs)), s), Th.Ends.in(s, d))))

# the two programs, their blocks and frames
def Fine(~limits: Cfg.Limits, +p: Fs.Prog, +bs: M.Bs(), +fs: M.Fs(), +gs: M.Fs()) -> Data:
  K.P2(Je.Ok(p), K.P2(Rc.Has(Js.New(~limits, p), bs), {L.Frames.is_none(gs) == L.Frames.is_none(fs) : Bool}))

def steps.above(~limits: Cfg.Limits, +p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +i: Nat, +s: Fl.State, z: Fine(~limits, p, bs, fs, gs), +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, fs)), fs),
  +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, fs))) == Fl.Step.next{s} : Fl.Step}, h: Th.Ends.in(s, d)) -> Follows(p, c, d, fs, gs):
  match z:
    case Tuple{+ok, Tuple{+has, +n}}:
      next.follows(~limits, p, ok, bs, has, i, c, d, fs, gs, n, s, a, q, h)

def steps.block(~limits: Cfg.Limits, +p: Fs.Prog, +bs: M.Bs(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +js: M.Fs(), +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), h: Steps(bs, Ss.Call.block{f, w, vs, js}, d, fs)) -> Follows(p, Ss.Call.block{f, w, vs, js}, d, fs, gs):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{Tuple{+q, +a}, +e}}}:
      steps.above(~limits, p, bs, Ss.Call.block{f, w, vs, js}, d, fs, gs, i, s, z,
        P.above.down(i, bs, Ss.Call.step(bs, Ss.Call.block{f, w, vs, Fr.On(js, fs)}), Fr.On(js, fs), js, fs, {==}, Rc.block.above(w, i, bs, f, vs, Fr.On(js, fs), a)), q, e)

# a state that evaluates a value keeps the frames of the call
def steps.eval(~limits: Cfg.Limits, +p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +v: Fl.Val, +js: M.Fs(), z: Fine(~limits, p, bs, fs, gs), +e: {Ss.Call.step(bs, L.Call.over(c, fs)) == Fl.Step.next{Rk.Eval.state(v, Fr.On(js, fs))} : Fl.Step}, h: Steps(bs, c, d, fs)) -> Follows(p, c, d, fs, gs):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{Tuple{+q, +a}, +g}}}:
      steps.above(~limits, p, bs, c, d, fs, gs, i, s, z,
        (%Equal.sym(Fl.Step, Ss.Call.step(bs, L.Call.over(c, fs)), Fl.Step.next{Rk.Eval.state(v, Fr.On(js, fs))}, e) : Ss.Above(i, bs, _, fs);
          P.above.down(i, bs, Fl.Step.next{Rk.Eval.state(v, Fr.On(js, fs))}, Fr.On(js, fs), js, fs, {==},
            (%e : Ss.Above(i, bs, _, Ss.Step.frames(_)); a))), q, g)

# there is no path where the program stops
def halted(-G: Type, t: Fl.Step, +i: Nat, +bs: M.Bs(), h: Nx.Halts(t), a: Ss.Above(i, bs, t, Ss.Step.frames(t))) -> G:
  match t:
    case Fl.Step.stuck{}:
      Lp.no.stuck(G, i, bs, Nil{}, a)
    case Fl.Step.wrong{}:
      Lp.no.wrong(G, i, bs, Nil{}, a)
    case Fl.Step.next{_}:
      Empty.absurd(G, h)
    case Fl.Step.done{_}:
      Empty.absurd(G, h)

def steps.none(+p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +e: Nx.Halts(Ss.Call.step(bs, L.Call.over(c, fs))), h: Steps(bs, c, d, fs)) -> Follows(p, c, d, fs, gs):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{Tuple{_, +a}, _}}}:
      halted(Follows(p, c, d, fs, gs), Ss.Call.step(bs, L.Call.over(c, fs)), i, bs, e, a)

# a call that goes over is as far as the next one
def steps.pass(+bs: M.Bs(), +c: Ss.Call, +e: Ss.Call, +d: Ss.Call, +fs: M.Fs(), g: {Ss.Call.step(bs, L.Call.over(c, fs)) == Ss.Call.step(bs, L.Call.over(e, fs)) : Fl.Step}, h: Steps(bs, c, d, fs)) -> Steps(bs, e, d, fs):
  %g : J.Ex(Nat, +i => J.Ex(Fl.State, +s => K.P2(Ss.Path(i, bs, _, s), Th.Ends.in(s, d))))
  h

def follows.back(+p: Fs.Prog, +c: Ss.Call, +e: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), g: {Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)) == Ss.Call.step(Js.Raw(p), L.Call.over(e, gs)) : Fl.Step}, h: Follows(p, e, d, fs, gs)) -> Follows(p, c, d, fs, gs):
  %Equal.sym(Fl.Step, Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Ss.Call.step(Js.Raw(p), L.Call.over(e, gs)), g) :
    Either<&2, &2, Vj.Wrong(Js.Raw(p), _), J.Ex(Ss.Call, +d0 => K.P2({d == L.Call.over(d0, fs) : Ss.Call}, Comes(Js.Raw(p), _, L.Call.over(d0, gs))))>
  h

def pass.on(+bs: M.Bs(), +c: Ss.Call, +e: Ss.Call, +fs: M.Fs(), +q: {Th.Call.then(c) == Th.Then.pass{e} : Th.Then}) -> {Ss.Call.step(bs, L.Call.over(c, fs)) == Ss.Call.step(bs, L.Call.over(e, fs)) : Fl.Step}:
  pass.step(bs, L.Call.over(c, fs), L.Call.over(e, fs), Equal.trans(Th.Then, Th.Call.then(L.Call.over(c, fs)), Then.over(Th.Call.then(c), fs), Then.over(Th.Then.pass{e}, fs), then.over(c, fs),
    Equal.cong(Th.Then, Th.Then, z => Then.over(z, fs), Th.Call.then(c), Th.Then.pass{e}, q)))

# Which call it goes over into
# ----------------------------

def Is.flat(d: Ss.Call) -> Bool:
  match d:
    case Ss.Call.done{_}:
      True{}
    case Ss.Call.block{_, _, _, _}:
      True{}
    case _:
      False{}

def Is.block(d: Ss.Call) -> Bool:
  match d:
    case Ss.Call.block{_, _, _, _}:
      True{}
    case _:
      False{}

# at most a call of a function follows apply
def Is.near(d: Ss.Call) -> Bool:
  match d:
    case Ss.Call.call{_, _, _, _, _}:
      True{}
    case +e:
      Is.flat(e)

def All.pass(t: Th.Then, -k: Ss.Call -> Bool) -> Data:
  match t:
    case Th.Then.pass{d}:
      {k(d) == True{} : Bool}
    case _:
      Unit

def give.flat(+v: Fl.Val, js: M.Fs()) -> {Is.flat(Ss.Give.call(v, js)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

def give.near(+v: Fl.Val, js: M.Fs()) -> {Is.near(Ss.Give.call(v, js)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

def pair.flat(z: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +js: M.Fs()) -> All.pass(Th.Pair.then(z, q, a, b, js), x => Is.flat(x)):
  match z:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def two.flat(t: Maybe<&2, Fl.Two>, +v: Fl.Val, +js: M.Fs()) -> All.pass(Th.Two.then(t, v, js), x => Is.flat(x)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair.flat(Cd.Quan.is_dead(q), q, a, b, js)
    case None{}:
      give.flat(v, js)

def not.flat(v: Fl.Val, +js: M.Fs()) -> All.pass(Th.Not.then(v, js), x => Is.flat(x)):
  match v:
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.lab{+a}:
      two.flat(Fl.Val.two(Fl.Val.lab{a}), Fl.Val.lab{a}, js)
    case Fl.Val.rfl{}:
      two.flat(Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, js)
    case Fl.Val.opq{}:
      two.flat(Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, js)
    case Fl.Val.tup{+a, +b, +c}:
      two.flat(Fl.Val.two(Fl.Val.tup{a, b, c}), Fl.Val.tup{a, b, c}, js)
    case Fl.Val.ctor{+a, +b}:
      two.flat(Fl.Val.two(Fl.Val.ctor{a, b}), Fl.Val.ctor{a, b}, js)
    case Fl.Val.nat{+a}:
      two.flat(Fl.Val.two(Fl.Val.nat{a}), Fl.Val.nat{a}, js)
    case Fl.Val.u32{+a}:
      two.flat(Fl.Val.two(Fl.Val.u32{a}), Fl.Val.u32{a}, js)
    case Fl.Val.word{+a, +b}:
      two.flat(Fl.Val.two(Fl.Val.word{a, b}), Fl.Val.word{a, b}, js)
    case Fl.Val.odd{+a}:
      two.flat(Fl.Val.two(Fl.Val.odd{a}), Fl.Val.odd{a}, js)
    case Fl.Val.fun{+a, +b}:
      two.flat(Fl.Val.two(Fl.Val.fun{a, b}), Fl.Val.fun{a, b}, js)
    case Fl.Val.nil{}:
      two.flat(Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, js)
    case Fl.Val.con{+a, +b}:
      two.flat(Fl.Val.two(Fl.Val.con{a, b}), Fl.Val.con{a, b}, js)

def eval.flat(z: Bool, +v: Fl.Val, +js: M.Fs()) -> All.pass(Th.Eval.then(z, v, js), x => Is.flat(x)):
  match z:
    case True{}:
      give.flat(v, js)
    case False{}:
      not.flat(v, js)

def app.block(f: Fl.Val, +d: Bool, +x: Fl.Val, +js: M.Fs()) -> All.pass(Th.App.then(d, f, x, js), y => Is.block(y)):
  match f:
    case Fl.Val.fun{_, _}:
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

def apply.block(z: Bool, t: Bool, +f: Fl.Val, +x: Fl.Val, +js: M.Fs()) -> All.pass(Th.Apply.then(z, t, f, x, js), y => Is.block(y)):
  match z t:
    case True{} True{}:
      app.block(f, True{}, x, js)
    case True{} False{}:
      app.block(f, True{}, x, js)
    case False{} False{}:
      app.block(f, False{}, x, js)
    case False{} True{}:
      Unit{}

def lab.near(y: Fl.Val, +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +js: M.Fs()) -> All.pass(Th.List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, y}, js), x => Is.near(x)):
  match y:
    case Fl.Val.con{_, _}:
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

def con.near(a: Fl.Val, +t: Bool, +f: Fl.Val, +y: Fl.Val, +js: M.Fs()) -> All.pass(Th.List.then(t, f, Fl.Val.con{a, y}, js), x => Is.near(x)):
  match a:
    case Fl.Val.lab{+q}:
      lab.near(y, t, f, q, js)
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

def list.near(xs: Fl.Val, +t: Bool, +f: Fl.Val, +js: M.Fs()) -> All.pass(Th.List.then(t, f, xs, js), x => Is.near(x)):
  match xs:
    case Fl.Val.nil{}:
      give.near(f, js)
    case Fl.Val.con{+a, +y}:
      con.near(a, t, f, y, js)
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

# All calls
# ---------

# c gives the value v to the first of the frames below it, at once: the role is at this frame now (Now.give), and so is the source program
def Hands(+c: Ss.Call) -> Data:
  J.Ex(Fl.Val, v => Either<&2, &2, {c == Ss.Call.done{v} : Ss.Call}, {Th.Call.then(c) == Th.Then.pass{Ss.Call.done{v}} : Th.Then}>)

def Follow(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs()) -> Data:
  Either<&2, &2, Hands(c), Follows(p, c, d, fs, gs)>

def flat.on(~limits: Cfg.Limits, e: Ss.Call, +p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), +q: {Th.Call.then(c) == Th.Then.pass{e} : Th.Then}, k: {Is.flat(e) == True{} : Bool}, h: Steps(bs, c, d, fs)) -> Follow(p, c, d, fs, gs):
  match e:
    case Ss.Call.done{+v}:
      Inl{(v, Inr{q})}
    case Ss.Call.block{+f, +w, +vs, +js}:
      Inr{follows.back(p, c, Ss.Call.block{f, w, vs, js}, d, fs, gs, pass.on(Js.Raw(p), c, Ss.Call.block{f, w, vs, js}, gs, q),
        steps.block(~limits, p, bs, f, w, vs, js, d, fs, gs, z, steps.pass(bs, c, Ss.Call.block{f, w, vs, js}, d, fs, pass.on(bs, c, Ss.Call.block{f, w, vs, js}, fs, q), h)))}
    case Ss.Call.eval{_, _}:
      K.ff(Follow(p, c, d, fs, gs), k)
    case Ss.Call.apply{_, _, _, _}:
      K.ff(Follow(p, c, d, fs, gs), k)
    case Ss.Call.call{_, _, _, _, _}:
      K.ff(Follow(p, c, d, fs, gs), k)

def block.on(~limits: Cfg.Limits, e: Ss.Call, +p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), +q: {Th.Call.then(c) == Th.Then.pass{e} : Th.Then}, k: {Is.block(e) == True{} : Bool}, h: Steps(bs, c, d, fs)) -> Follows(p, c, d, fs, gs):
  match e:
    case Ss.Call.block{+f, +w, +vs, +js}:
      follows.back(p, c, Ss.Call.block{f, w, vs, js}, d, fs, gs, pass.on(Js.Raw(p), c, Ss.Call.block{f, w, vs, js}, gs, q),
        steps.block(~limits, p, bs, f, w, vs, js, d, fs, gs, z, steps.pass(bs, c, Ss.Call.block{f, w, vs, js}, d, fs, pass.on(bs, c, Ss.Call.block{f, w, vs, js}, fs, q), h)))
    case Ss.Call.done{_}:
      K.ff(Follows(p, c, d, fs, gs), k)
    case Ss.Call.eval{_, _}:
      K.ff(Follows(p, c, d, fs, gs), k)
    case Ss.Call.apply{_, _, _, _}:
      K.ff(Follows(p, c, d, fs, gs), k)
    case Ss.Call.call{_, _, _, _, _}:
      K.ff(Follows(p, c, d, fs, gs), k)

# what the step of c is, on the frames fs. t: Call.then of c
def Tells(+bs: M.Bs(), +t: Th.Then, +c: Ss.Call, +fs: M.Fs()) -> Data:
  Nx.Is.then(bs, Then.over(t, fs), Ss.Call.step(bs, L.Call.over(c, fs)))

def call.on(~limits: Cfg.Limits, t: Th.Then, +p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), +q: {Th.Call.then(c) == t : Th.Then}, k: All.pass(t, y => Is.block(y)), +w: Tells(bs, t, c, fs), h: Steps(bs, c, d, fs)) -> Follows(p, c, d, fs, gs):
  match t:
    case Th.Then.pass{+e}:
      block.on(~limits, e, p, bs, c, d, fs, gs, z, q, k, h)
    case Th.Then.eval{+v, +js}:
      steps.eval(~limits, p, bs, c, d, fs, gs, v, js, z, w, h)
    case Th.Then.none{}:
      steps.none(p, bs, c, d, fs, gs, w, h)

def eval.at(~limits: Cfg.Limits, t: Th.Then, +p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), +q: {Th.Call.then(c) == t : Th.Then}, k: All.pass(t, y => Is.flat(y)), +w: Tells(bs, t, c, fs), h: Steps(bs, c, d, fs)) -> Follow(p, c, d, fs, gs):
  match t:
    case Th.Then.pass{+e}:
      flat.on(~limits, e, p, bs, c, d, fs, gs, z, q, k, h)
    case Th.Then.eval{+v, +js}:
      Inr{steps.eval(~limits, p, bs, c, d, fs, gs, v, js, z, w, h)}
    case Th.Then.none{}:
      Inr{steps.none(p, bs, c, d, fs, gs, w, h)}

def tells(+bs: M.Bs(), +c: Ss.Call, +fs: M.Fs(), h: Nx.Is.then(bs, Th.Call.then(L.Call.over(c, fs)), Ss.Call.step(bs, L.Call.over(c, fs)))) -> Tells(bs, Th.Call.then(c), c, fs):
  %then.over(c, fs) : Nx.Is.then(bs, _, Ss.Call.step(bs, L.Call.over(c, fs)))
  h

def call.at(~limits: Cfg.Limits, +p: Fs.Prog, +bs: M.Bs(), +t: Bool, +u: List<&2, Word(8n)>, +f: Fl.Val, +x: Fl.Val, +js: M.Fs(), +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), h: Steps(bs, Ss.Call.call{t, u, f, x, js}, d, fs)) -> Follows(p, Ss.Call.call{t, u, f, x, js}, d, fs, gs):
  +c = {Ss.Call.call{t, u, f, x, js} : Ss.Call}
  call.on(~limits, Th.Call.then(c), p, bs, c, d, fs, gs, z, {==}, apply.block(Sd.Name.is_eq(u, Cd.Name.quan(True{})), t, f, x, js), tells(bs, c, fs, Nx.the_next_call(bs, Ss.Call.call{t, u, f, x, Fr.On(js, fs)})), h)

def near.on(~limits: Cfg.Limits, e: Ss.Call, +p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), +q: {Th.Call.then(c) == Th.Then.pass{e} : Th.Then}, k: {Is.near(e) == True{} : Bool}, h: Steps(bs, c, d, fs)) -> Follow(p, c, d, fs, gs):
  match e:
    case Ss.Call.call{+t, +u, +f, +x, +js}:
      Inr{follows.back(p, c, Ss.Call.call{t, u, f, x, js}, d, fs, gs, pass.on(Js.Raw(p), c, Ss.Call.call{t, u, f, x, js}, gs, q),
        call.at(~limits, p, bs, t, u, f, x, js, d, fs, gs, z, steps.pass(bs, c, Ss.Call.call{t, u, f, x, js}, d, fs, pass.on(bs, c, Ss.Call.call{t, u, f, x, js}, fs, q), h)))}
    case Ss.Call.done{+v}:
      flat.on(~limits, Ss.Call.done{v}, p, bs, c, d, fs, gs, z, q, {==}, h)
    case Ss.Call.block{+f, +w, +vs, +js}:
      flat.on(~limits, Ss.Call.block{f, w, vs, js}, p, bs, c, d, fs, gs, z, q, {==}, h)
    case Ss.Call.eval{_, _}:
      K.ff(Follow(p, c, d, fs, gs), k)
    case Ss.Call.apply{_, _, _, _}:
      K.ff(Follow(p, c, d, fs, gs), k)

def apply.at(~limits: Cfg.Limits, t: Th.Then, +p: Fs.Prog, +bs: M.Bs(), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), +q: {Th.Call.then(c) == t : Th.Then}, k: All.pass(t, y => Is.near(y)), +w: Tells(bs, t, c, fs), h: Steps(bs, c, d, fs)) -> Follow(p, c, d, fs, gs):
  match t:
    case Th.Then.pass{+e}:
      near.on(~limits, e, p, bs, c, d, fs, gs, z, q, k, h)
    case Th.Then.eval{+v, +js}:
      Inr{steps.eval(~limits, p, bs, c, d, fs, gs, v, js, z, w, h)}
    case Th.Then.none{}:
      Inr{steps.none(p, bs, c, d, fs, gs, w, h)}

def steps.follow(~limits: Cfg.Limits, c: Ss.Call, +p: Fs.Prog, +bs: M.Bs(), +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), z: Fine(~limits, p, bs, fs, gs), h: Steps(bs, c, d, fs)) -> Follow(p, c, d, fs, gs):
  match c:
    case Ss.Call.done{+v}:
      Inl{(v, Inl{{==}})}
    case Ss.Call.block{+f, +w, +vs, +js}:
      Inr{steps.block(~limits, p, bs, f, w, vs, js, d, fs, gs, z, h)}
    case Ss.Call.eval{+v, +js}:
      eval.at(~limits, Th.Call.then(Ss.Call.eval{v, js}), p, bs, Ss.Call.eval{v, js}, d, fs, gs, z, {==}, eval.flat(Fl.Val.is_data(v), v, js), tells(bs, Ss.Call.eval{v, js}, fs, Nx.the_next_call(bs, Ss.Call.eval{v, Fr.On(js, fs)})), h)
    case Ss.Call.apply{+t, +f, +xs, +js}:
      apply.at(~limits, Th.Call.then(Ss.Call.apply{t, f, xs, js}), p, bs, Ss.Call.apply{t, f, xs, js}, d, fs, gs, z, {==}, list.near(xs, t, f, js), tells(bs, Ss.Call.apply{t, f, xs, js}, fs, Nx.the_next_call(bs, Ss.Call.apply{t, f, xs, Fr.On(js, fs)})), h)
    case Ss.Call.call{+t, +u, +f, +x, +js}:
      Inr{call.at(~limits, p, bs, t, u, f, x, js, d, fs, gs, z, h)}

# both
def Then.source(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs()) -> Data:
  Either<&2, &2, Passes(p, c, d, fs, gs), Follow(p, c, d, fs, gs)>

# LAW: a role is at the call c on the frames fs, and the law round gives its next call d: c goes over into d, or some steps lead to d. Then its source
# program comes from c on its frames gs to the same call on gs, or it is wrong. Else (Hands) c gives its value to the first frame of fs at once
def the_source_follows(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Rc.Has(Js.New(~limits, p), bs), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +n: {L.Frames.is_none(gs) == L.Frames.is_none(fs) : Bool},
  h: Either<&2, &2, Th.Goes.over(L.Call.over(c, fs), d), Steps(bs, c, d, fs)>) -> Then.source(p, c, d, fs, gs):
  match h:
    case Inl{g}:
      Inl{passes(p, c, d, fs, gs, g)}
    case Inr{g}:
      Inr{steps.follow(~limits, c, p, bs, d, fs, gs, (ok, (has, n)), g)}

# with the limits of a target, so that the solver sees it
def wasm.follows(+p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Rc.Has(Js.New(~Tune.limits(), p), bs), +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +n: {L.Frames.is_none(gs) == L.Frames.is_none(fs) : Bool},
  h: Either<&2, &2, Th.Goes.over(L.Call.over(c, fs), d), Steps(bs, c, d, fs)>) -> Then.source(p, c, d, fs, gs):
  the_source_follows(~Tune.limits(), p, ok, bs, has, c, d, fs, gs, n, h)
