# The code machine: what becomes of a frame
# =========================================
#
# A step looks at the frames only to give a value to the first one. So a frame f that waits is there after j steps, on the same frames, or the machine gave
# it a value before (Fate). Or the run has come to an end.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Cd

def Fs() -> Data:
  List<&2, Cd.Frame>

# One step
# --------

def is_next(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

def is_nilv(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      True{}
    case _:
      False{}

def some.nilv(v: Maybe<&2, Cd.Val>) -> Bool:
  match v:
    case Some{x}:
      is_nilv(x)
    case None{}:
      False{}

def is_pair(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.tup{_, _, _}:
      True{}
    case _:
      False{}

# the instruction can give a value to the first frame
def Code.gives(+kd: List<&2, Cd.Def>, +e: Cd.Val, c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.ret{_}:
      True{}
    case Cd.Code.lit{v}:
      Bool.not(is_pair(v))
    case Cd.Code.eval{_}:
      True{}
    case Cd.Code.apply{_, _, p}:
      some.nilv(Cd.Atom.val(kd, e, p))
    case Cd.Code.min{_, _}:
      True{}
    case _:
      False{}

# s is what a step on the frames fs gives. z: it can give a value to the first one
type Move<-s: Cd.Step, -fs: Fs(), -z: Bool> is Data:
  Move.on{c: Cd.Code, e: Cd.Val, gs: Fs(), q: {s == Cd.Step.next{Cd.State{c, e, List.append(&2, Cd.Frame, gs, fs)}} : Cd.Step}}
  Move.ret{v: Cd.Val, q: {s == Cd.Step.ret(v, fs) : Cd.Step}, h: {z == True{} : Bool}}
  Move.stuck{q: {s == Cd.Step.stuck{} : Cd.Step}}
  Move.wrong{q: {s == Cd.Step.wrong{} : Cd.Step}}

def mv.at(-z: Bool, +c: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.next{Cd.State{c, e, fs}}, fs, z>:
  Move.on{c, e, Nil{}, {==}}

def mv.with(-z: Bool, m: Maybe<&2, Cd.Val>, -g: Cd.Val -> Cd.Step, -fs: Fs(), h: @+x: Cd.Val -> Move<g(x), fs, z>) -> Move<Cd.Step.with(m, g), fs, z>:
  match m:
    case Some{+x}:
      h(x)
    case None{}:
      Move.wrong{{==}}

def mv.with2(-z: Bool, m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -g: Cd.Val -> Cd.Val -> Cd.Step, -fs: Fs(), h: @+x: Cd.Val -> @+y: Cd.Val -> Move<g(x, y), fs, z>) -> Move<Cd.Step.with2(m, n, g), fs, z>:
  match m n:
    case Some{+x} Some{+y}:
      h(x, y)
    case Some{_} None{}:
      Move.wrong{{==}}
    case None{} _:
      Move.wrong{{==}}

def mv.lit(v: Cd.Val, -fs: Fs()) -> Move<Cd.Step.lit(v, fs), fs, Bool.not(is_pair(v))>:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      Move.on{Cd.Code.lit{a}, Cd.Val.nil{}, [Cd.Frame{Cd.Code.push{Cd.Code.pair_b(q), [Cd.Atom.loc{0n}], Cd.Code.lit{b}}, Cd.Val.nil{}}], {==}}
    case Cd.Val.lab{+k}:
      Move.ret{Cd.Val.lab{k}, {==}, {==}}
    case Cd.Val.rfl{}:
      Move.ret{Cd.Val.rfl{}, {==}, {==}}
    case Cd.Val.opq{}:
      Move.ret{Cd.Val.opq{}, {==}, {==}}
    case Cd.Val.fun{+d, +f, +vs}:
      Move.ret{Cd.Val.fun{d, f, vs}, {==}, {==}}
    case Cd.Val.exp{+f, +vs}:
      Move.ret{Cd.Val.exp{f, vs}, {==}, {==}}
    case Cd.Val.pap{+k, +d, +vs}:
      Move.ret{Cd.Val.pap{k, d, vs}, {==}, {==}}
    case Cd.Val.nil{}:
      Move.ret{Cd.Val.nil{}, {==}, {==}}
    case Cd.Val.con{+a, +b}:
      Move.ret{Cd.Val.con{a, b}, {==}, {==}}

def mv.tup(-z: Bool, dead: Bool, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, -fs: Fs()) -> Move<Cd.Step.eval.tup(dead, q, a, b, fs), fs, z>:
  match dead:
    case True{}:
      Move.on{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{b, Cd.Val.nil{}}, [Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.nil{}}}], {==}}
    case False{}:
      Move.on{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{a, Cd.Val.nil{}}, [Cd.Frame{Cd.Code.pair_a(q), Cd.Val.con{b, Cd.Val.nil{}}}], {==}}

def mv.eval(-z: Bool, +h: {z == True{} : Bool}, v: Cd.Val, -fs: Fs()) -> Move<Cd.Step.eval(v, fs), fs, z>:
  match v:
    case Cd.Val.exp{+f, +vs}:
      mv.at(z, f, vs, fs)
    case Cd.Val.tup{+q, +a, +b}:
      mv.tup(z, Cd.Quan.is_dead(q), q, a, b, fs)
    case Cd.Val.lab{+k}:
      Move.ret{Cd.Val.lab{k}, {==}, h}
    case Cd.Val.rfl{}:
      Move.ret{Cd.Val.rfl{}, {==}, h}
    case Cd.Val.opq{}:
      Move.ret{Cd.Val.opq{}, {==}, h}
    case Cd.Val.fun{+d, +f, +vs}:
      Move.ret{Cd.Val.fun{d, f, vs}, {==}, h}
    case Cd.Val.pap{+k, +d, +vs}:
      Move.ret{Cd.Val.pap{k, d, vs}, {==}, h}
    case Cd.Val.nil{}:
      Move.ret{Cd.Val.nil{}, {==}, h}
    case Cd.Val.con{+a, +b}:
      Move.ret{Cd.Val.con{a, b}, {==}, h}

def mv.if(-z: Bool, b: Bool, +c: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.if(b, Cd.State{c, e, fs}), fs, z>:
  match b:
    case True{}:
      mv.at(z, c, e, fs)
    case False{}:
      Move.stuck{{==}}

def mv.jump(-z: Bool, d: Maybe<&2, Cd.Def>, -fs: Fs()) -> Move<Cd.Step.jump(d, fs), fs, z>:
  match d:
    case Some{Cd.Def.run{_, +c}}:
      mv.at(z, c, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}, fs)
    case Some{Cd.Def.fun{_, _, _}}:
      Move.wrong{{==}}
    case None{}:
      Move.wrong{{==}}

def mv.call(-z: Bool, d: Maybe<&2, Cd.Def>, +vs: Cd.Val, -fs: Fs()) -> Move<Cd.Step.call(d, vs, fs), fs, z>:
  match d:
    case Some{Cd.Def.fun{_, _, +c}}:
      mv.at(z, c, Cd.Val.con{vs, Cd.Val.nil{}}, fs)
    case Some{Cd.Def.run{_, _}}:
      Move.wrong{{==}}
    case None{}:
      Move.wrong{{==}}

def mv.pap(-z: Bool, ok: Bool, +ds: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +vs: Cd.Val, +d: Bool, +x: Cd.Val, -fs: Fs()) -> Move<Cd.Step.app.pap(ok, ds, k, vs, d, x, fs), fs, z>:
  match ok:
    case True{}:
      mv.call(z, Cd.Def.find(ds, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs)
    case False{}:
      Move.stuck{{==}}

def mv.app(-z: Bool, +ds: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, +x: Cd.Val, -fs: Fs()) -> Move<Cd.Step.app(ds, d, f, x, fs), fs, z>:
  match f:
    case Cd.Val.fun{+d2, +g, +vs}:
      mv.if(z, Cd.Bool.is_eq(d, d2), g, Cd.Val.snoc(vs, x), fs)
    case Cd.Val.pap{+k, +d2, +vs}:
      mv.pap(z, Cd.Bool.is_eq(d, d2), ds, k, vs, d, x, fs)
    case Cd.Val.lab{_}:
      Move.stuck{{==}}
    case Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Cd.Val.opq{}:
      Move.stuck{{==}}
    case Cd.Val.tup{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Cd.Val.nil{}:
      Move.stuck{{==}}
    case Cd.Val.con{_, _}:
      Move.stuck{{==}}

def app.nil(gs: Fs()) -> {List.append(&2, Cd.Frame, gs, Nil{}) == gs : Fs()}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      Equal.cong(Fs(), Fs(), z => Con{g, z}, List.append(&2, Cd.Frame, rest, Nil{}), rest, app.nil(rest))

def app.app(as: Fs(), +bs: Fs(), +cs: Fs()) -> {List.append(&2, Cd.Frame, as, List.append(&2, Cd.Frame, bs, cs)) == List.append(&2, Cd.Frame, List.append(&2, Cd.Frame, as, bs), cs) : Fs()}:
  match as:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      Equal.cong(Fs(), Fs(), z => Con{g, z}, List.append(&2, Cd.Frame, rest, List.append(&2, Cd.Frame, bs, cs)), List.append(&2, Cd.Frame, List.append(&2, Cd.Frame, rest, bs), cs), app.app(rest, bs, cs))

# the frame of the arguments xs that are left
def rest.fs(t: Bool, xs: Cd.Val) -> Fs():
  match xs:
    case Cd.Val.con{a, b}:
      [Cd.Frame{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, Cd.Val.con{Cd.Val.con{a, b}, Cd.Val.nil{}}}]
    case _:
      Nil{}

def rest.is(+t: Bool, xs: Cd.Val, -fs: Fs()) -> {List.append(&2, Cd.Frame, rest.fs(t, xs), fs) == Cd.Step.apply.rest(t, xs, fs) : Fs()}:
  match xs:
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

# a call gives no value: so it moves on fewer frames too
def call.up(-z: Bool, d: Maybe<&2, Cd.Def>, +vs: Cd.Val, +gs: Fs(), -fs: Fs()) -> Move<Cd.Step.call(d, vs, List.append(&2, Cd.Frame, gs, fs)), fs, z>:
  match d:
    case Some{Cd.Def.fun{_, _, +c}}:
      Move.on{c, Cd.Val.con{vs, Cd.Val.nil{}}, gs, {==}}
    case Some{Cd.Def.run{_, _}}:
      Move.wrong{{==}}
    case None{}:
      Move.wrong{{==}}

def pap.up(-z: Bool, ok: Bool, +ds: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +vs: Cd.Val, +d: Bool, +x: Cd.Val, +gs: Fs(), -fs: Fs()) -> Move<Cd.Step.app.pap(ok, ds, k, vs, d, x, List.append(&2, Cd.Frame, gs, fs)), fs, z>:
  match ok:
    case True{}:
      call.up(z, Cd.Def.find(ds, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), gs, fs)
    case False{}:
      Move.stuck{{==}}

def if.up(-z: Bool, b: Bool, +c: Cd.Code, +e: Cd.Val, +gs: Fs(), -fs: Fs()) -> Move<Cd.Step.if(b, Cd.State{c, e, List.append(&2, Cd.Frame, gs, fs)}), fs, z>:
  match b:
    case True{}:
      Move.on{c, e, gs, {==}}
    case False{}:
      Move.stuck{{==}}

def app.up(-z: Bool, +ds: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, +x: Cd.Val, +gs: Fs(), -fs: Fs()) -> Move<Cd.Step.app(ds, d, f, x, List.append(&2, Cd.Frame, gs, fs)), fs, z>:
  match f:
    case Cd.Val.fun{+d2, +g, +vs}:
      if.up(z, Cd.Bool.is_eq(d, d2), g, Cd.Val.snoc(vs, x), gs, fs)
    case Cd.Val.pap{+k, +d2, +vs}:
      pap.up(z, Cd.Bool.is_eq(d, d2), ds, k, vs, d, x, gs, fs)
    case Cd.Val.lab{_}:
      Move.stuck{{==}}
    case Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Cd.Val.opq{}:
      Move.stuck{{==}}
    case Cd.Val.tup{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Cd.Val.nil{}:
      Move.stuck{{==}}
    case Cd.Val.con{_, _}:
      Move.stuck{{==}}

def mv.apply.if(-z: Bool, +ds: List<&2, Cd.Def>, dead: Bool, t: Bool, +f: Cd.Val, +x: Cd.Val, +gs: Fs(), -fs: Fs()) -> Move<Cd.Step.apply.if(ds, dead, t, f, x, List.append(&2, Cd.Frame, gs, fs)), fs, z>:
  match dead t:
    case True{} _:
      app.up(z, ds, True{}, f, x, gs, fs)
    case False{} False{}:
      app.up(z, ds, False{}, f, x, gs, fs)
    case False{} True{}:
      Move.on{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{x, Cd.Val.nil{}}, Con{Cd.Frame{Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Val.con{f, Cd.Val.nil{}}}, gs}, {==}}

def mv.apply(-z: Bool, +ds: List<&2, Cd.Def>, +t: Bool, +f: Cd.Val, xs: Cd.Val, -fs: Fs(), h: {is_nilv(xs) == z : Bool}) -> Move<Cd.Step.apply(ds, t, f, xs, fs), fs, z>:
  match xs:
    case Cd.Val.nil{}:
      Move.ret{f, {==}, Equal.sym(Bool, True{}, z, h)}
    case Cd.Val.con{Cd.Val.lab{+q}, Cd.Val.con{+x, +rest}}:
      %rest.is(t, rest, fs) : Move<Cd.Step.apply.if(ds, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, _), fs, z>
      mv.apply.if(z, ds, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, rest.fs(t, rest), fs)
    case Cd.Val.lab{_}:
      Move.wrong{{==}}
    case Cd.Val.rfl{}:
      Move.wrong{{==}}
    case Cd.Val.opq{}:
      Move.wrong{{==}}
    case Cd.Val.tup{_, _, _}:
      Move.wrong{{==}}
    case Cd.Val.fun{_, _, _}:
      Move.wrong{{==}}
    case Cd.Val.exp{_, _}:
      Move.wrong{{==}}
    case Cd.Val.pap{_, _, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.rfl{}, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.opq{}, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.tup{_, _, _}, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.fun{_, _, _}, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.exp{_, _}, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.pap{_, _, _}, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.nil{}, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.con{_, _}, _}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.lab{_}, Cd.Val.lab{_}}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.lab{_}, Cd.Val.rfl{}}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.lab{_}, Cd.Val.opq{}}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.lab{_}, Cd.Val.tup{_, _, _}}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.lab{_}, Cd.Val.fun{_, _, _}}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.lab{_}, Cd.Val.exp{_, _}}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.lab{_}, Cd.Val.pap{_, _, _}}:
      Move.wrong{{==}}
    case Cd.Val.con{Cd.Val.lab{_}, Cd.Val.nil{}}:
      Move.wrong{{==}}

def mv.more(-z: Bool, v: Cd.Val, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.more(v, h, m, e, fs), fs, z>:
  match v:
    case Cd.Val.con{_, _}:
      mv.at(z, h, e, fs)
    case Cd.Val.nil{}:
      mv.at(z, m, e, fs)
    case Cd.Val.lab{_}:
      Move.wrong{{==}}
    case Cd.Val.rfl{}:
      Move.wrong{{==}}
    case Cd.Val.opq{}:
      Move.wrong{{==}}
    case Cd.Val.tup{_, _, _}:
      Move.wrong{{==}}
    case Cd.Val.fun{_, _, _}:
      Move.wrong{{==}}
    case Cd.Val.exp{_, _}:
      Move.wrong{{==}}
    case Cd.Val.pap{_, _, _}:
      Move.wrong{{==}}

def mv.open(-z: Bool, v: Cd.Val, +c: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.open(v, c, e, fs), fs, z>:
  match v:
    case Cd.Val.con{+a, +b}:
      mv.at(z, c, Cd.Val.snoc(Cd.Val.snoc(e, a), b), fs)
    case Cd.Val.lab{_}:
      Move.wrong{{==}}
    case Cd.Val.rfl{}:
      Move.wrong{{==}}
    case Cd.Val.opq{}:
      Move.wrong{{==}}
    case Cd.Val.tup{_, _, _}:
      Move.wrong{{==}}
    case Cd.Val.fun{_, _, _}:
      Move.wrong{{==}}
    case Cd.Val.exp{_, _}:
      Move.wrong{{==}}
    case Cd.Val.pap{_, _, _}:
      Move.wrong{{==}}
    case Cd.Val.nil{}:
      Move.wrong{{==}}

def mv.split(-z: Bool, +d: Bool, v: Cd.Val, +c: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.split(d, v, c, e, fs), fs, z>:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      mv.if(z, Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), c, Cd.Val.snoc(Cd.Val.snoc(e, a), b), fs)
    case Cd.Val.lab{_}:
      Move.stuck{{==}}
    case Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Cd.Val.opq{}:
      Move.stuck{{==}}
    case Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.nil{}:
      Move.stuck{{==}}
    case Cd.Val.con{_, _}:
      Move.stuck{{==}}

def mv.unpair(-z: Bool, v: Cd.Val, +c: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.unpair(v, c, e, fs), fs, z>:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      mv.at(z, c, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(e, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), a), b), fs)
    case Cd.Val.lab{_}:
      Move.stuck{{==}}
    case Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Cd.Val.opq{}:
      Move.stuck{{==}}
    case Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.nil{}:
      Move.stuck{{==}}
    case Cd.Val.con{_, _}:
      Move.stuck{{==}}

def mv.pick(-z: Bool, hit: Bool, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.pick(hit, h, m, e, fs), fs, z>:
  match hit:
    case True{}:
      mv.at(z, h, e, fs)
    case False{}:
      mv.at(z, m, e, fs)

def mv.mat(-z: Bool, v: Cd.Val, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.mat(v, k, h, m, e, fs), fs, z>:
  match v:
    case Cd.Val.lab{+j}:
      mv.pick(z, Sd.Name.is_eq(j, k), h, m, e, fs)
    case Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Cd.Val.opq{}:
      Move.stuck{{==}}
    case Cd.Val.tup{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.nil{}:
      Move.stuck{{==}}
    case Cd.Val.con{_, _}:
      Move.stuck{{==}}

def mv.hit(-z: Bool, vs: Maybe<&2, Cd.Val>, +h: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.case.hit(vs, h, e, fs), fs, z>:
  match vs:
    case Some{+xs}:
      mv.at(z, h, Cd.Val.append(e, xs), fs)
    case None{}:
      Move.stuck{{==}}

def mv.case.if(-z: Bool, hit: Bool, vs: Maybe<&2, Cd.Val>, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.case.if(hit, vs, h, m, e, fs), fs, z>:
  match hit:
    case True{}:
      mv.hit(z, vs, h, e, fs)
    case False{}:
      mv.at(z, m, e, fs)

def mv.case.of(-z: Bool, +q: Bk.Quan, a: Cd.Val, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.case(Cd.Val.tup{q, a, t}, k, n, h, m, e, fs), fs, z>:
  match q a:
    case Bk.Quan.Q0{} Cd.Val.lab{_}:
      Move.stuck{{==}}
    case Bk.Quan.Q0{} Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Bk.Quan.Q0{} Cd.Val.opq{}:
      Move.stuck{{==}}
    case Bk.Quan.Q0{} Cd.Val.tup{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q0{} Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q0{} Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q0{} Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q0{} Cd.Val.nil{}:
      Move.stuck{{==}}
    case Bk.Quan.Q0{} Cd.Val.con{_, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q1{} Cd.Val.lab{+j}:
      mv.case.if(z, Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, e, fs)
    case Bk.Quan.Q1{} Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Bk.Quan.Q1{} Cd.Val.opq{}:
      Move.stuck{{==}}
    case Bk.Quan.Q1{} Cd.Val.tup{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q1{} Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q1{} Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q1{} Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q1{} Cd.Val.nil{}:
      Move.stuck{{==}}
    case Bk.Quan.Q1{} Cd.Val.con{_, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q2{} Cd.Val.lab{+j}:
      mv.case.if(z, Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, e, fs)
    case Bk.Quan.Q2{} Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Bk.Quan.Q2{} Cd.Val.opq{}:
      Move.stuck{{==}}
    case Bk.Quan.Q2{} Cd.Val.tup{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q2{} Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q2{} Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q2{} Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Bk.Quan.Q2{} Cd.Val.nil{}:
      Move.stuck{{==}}
    case Bk.Quan.Q2{} Cd.Val.con{_, _}:
      Move.stuck{{==}}

def mv.case(-z: Bool, v: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.case(v, k, n, h, m, e, fs), fs, z>:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      mv.case.of(z, q, a, b, k, n, h, m, e, fs)
    case Cd.Val.lab{_}:
      Move.stuck{{==}}
    case Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Cd.Val.opq{}:
      Move.stuck{{==}}
    case Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.nil{}:
      Move.stuck{{==}}
    case Cd.Val.con{_, _}:
      Move.stuck{{==}}

def mv.rfl(-z: Bool, v: Cd.Val, +c: Cd.Code, +e: Cd.Val, -fs: Fs()) -> Move<Cd.Step.rfl(v, Cd.State{c, e, fs}), fs, z>:
  match v:
    case Cd.Val.rfl{}:
      mv.at(z, c, e, fs)
    case Cd.Val.lab{_}:
      Move.stuck{{==}}
    case Cd.Val.opq{}:
      Move.stuck{{==}}
    case Cd.Val.tup{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.nil{}:
      Move.stuck{{==}}
    case Cd.Val.con{_, _}:
      Move.stuck{{==}}

def mv.min.of(-z: Bool, +h: {z == True{} : Bool}, m: Maybe<Bk.Term>, -fs: Fs()) -> Move<Cd.Step.min.of(m, fs), fs, z>:
  match m:
    case Some{Bk.Term.Lab{+k}}:
      Move.ret{Cd.Val.lab{k}, {==}, h}
    case Some{Bk.Term.Var{_}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Ref{_}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Ann{_, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Let{_, _, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Typ{_}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Min{_, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.All{_, _, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Lam{_, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.App{_, _, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Sig{_, _, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Tup{_, _, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Prj{_}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Enu{_}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Mat{_, _, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Efq{}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Eql{_, _, _}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Rfl{}}:
      Move.stuck{{==}}
    case Some{Bk.Term.Rwt{_, _, _}}:
      Move.stuck{{==}}
    case None{}:
      Move.stuck{{==}}

def mv.min(-z: Bool, +h: {z == True{} : Bool}, a: Cd.Val, b: Cd.Val, -fs: Fs()) -> Move<Cd.Step.min(a, b, fs), fs, z>:
  match a b:
    case Cd.Val.lab{+i} Cd.Val.lab{+j}:
      mv.min.of(z, h, El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), fs)
    case Cd.Val.lab{_} Cd.Val.rfl{}:
      Move.stuck{{==}}
    case Cd.Val.rfl{} _:
      Move.stuck{{==}}
    case Cd.Val.lab{_} Cd.Val.opq{}:
      Move.stuck{{==}}
    case Cd.Val.opq{} _:
      Move.stuck{{==}}
    case Cd.Val.lab{_} Cd.Val.tup{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.tup{_, _, _} _:
      Move.stuck{{==}}
    case Cd.Val.lab{_} Cd.Val.fun{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.fun{_, _, _} _:
      Move.stuck{{==}}
    case Cd.Val.lab{_} Cd.Val.exp{_, _}:
      Move.stuck{{==}}
    case Cd.Val.exp{_, _} _:
      Move.stuck{{==}}
    case Cd.Val.lab{_} Cd.Val.pap{_, _, _}:
      Move.stuck{{==}}
    case Cd.Val.pap{_, _, _} _:
      Move.stuck{{==}}
    case Cd.Val.lab{_} Cd.Val.nil{}:
      Move.stuck{{==}}
    case Cd.Val.nil{} _:
      Move.stuck{{==}}
    case Cd.Val.lab{_} Cd.Val.con{_, _}:
      Move.stuck{{==}}
    case Cd.Val.con{_, _} _:
      Move.stuck{{==}}

def mv.apply2(+ds: List<&2, Cd.Def>, -e: Cd.Val, +t: Bool, f: Maybe<&2, Cd.Val>, p: Maybe<&2, Cd.Val>, +fs: Fs()) -> Move<Cd.Step.with2(f, p, g => xs => Cd.Step.apply(ds, t, g, xs, fs)), fs, some.nilv(p)>:
  match f p:
    case Some{+g} Some{+xs}:
      mv.apply(is_nilv(xs), ds, t, g, xs, fs, {==})
    case Some{_} None{}:
      Move.wrong{{==}}
    case None{} _:
      Move.wrong{{==}}

# FACT
def move(+ds: List<&2, Cd.Def>, c: Cd.Code, +e: Cd.Val, +fs: Fs()) -> Move<Cd.State.step(ds, Cd.State{c, e, fs}), fs, Code.gives(ds, e, c)>:
  match c:
    case Cd.Code.ret{+a}:
      mv.with(True{}, Cd.Atom.val(ds, e, a), v => Cd.Step.ret(v, fs), fs, +v => Move.ret{v, {==}, {==}})
    case Cd.Code.lit{+v}:
      mv.lit(v, fs)
    case Cd.Code.eval{+a}:
      mv.with(True{}, Cd.Atom.val(ds, e, a), v => Cd.Step.eval(v, fs), fs, +v => mv.eval(True{}, {==}, v, fs))
    case Cd.Code.app{+d, +f, +x}:
      mv.with2(False{}, Cd.Atom.val(ds, e, f), Cd.Atom.val(ds, e, x), g => y => Cd.Step.app(ds, d, g, y, fs), fs, +g => +y => mv.app(False{}, ds, d, g, y, fs))
    case Cd.Code.apply{+t, +f, +p}:
      mv.apply2(ds, e, t, Cd.Atom.val(ds, e, f), Cd.Atom.val(ds, e, p), fs)
    case Cd.Code.call{+k, +as}:
      mv.with(False{}, Cd.Atom.vals(ds, e, as), vs => Cd.Step.call(Cd.Def.find(ds, k), vs, fs), fs, +vs => mv.call(False{}, Cd.Def.find(ds, k), vs, fs))
    case Cd.Code.jump{+k}:
      mv.jump(False{}, Cd.Def.find(ds, k), fs)
    case Cd.Code.push{+f, +as, +c2}:
      mv.with(False{}, Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, e, Con{Cd.Frame{f, vs}, fs}}}, fs, +vs => Move.on{c2, e, [Cd.Frame{f, vs}], {==}})
    case Cd.Code.tup{+q, +a, +b, +c2}:
      mv.with2(False{}, Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}}, fs, +x => +y => mv.at(False{}, c2, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs))
    case Cd.Code.con{+a, +b, +c2}:
      mv.with2(False{}, Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}}, fs, +x => +y => mv.at(False{}, c2, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs))
    case Cd.Code.clo{+d, +f, +as, +c2}:
      mv.with(False{}, Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, vs}), fs}}, fs, +vs => mv.at(False{}, c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, vs}), fs))
    case Cd.Code.exp{+f, +as, +c2}:
      mv.with(False{}, Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f, vs}), fs}}, fs, +vs => mv.at(False{}, c2, Cd.Val.snoc(e, Cd.Val.exp{f, vs}), fs))
    case Cd.Code.pap{+k, +d, +a, +c2}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), xs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, xs}), fs}}, fs, +xs => mv.at(False{}, c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, xs}), fs))
    case Cd.Code.open{+a, +c2}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), v => Cd.Step.open(v, c2, e, fs), fs, +v => mv.open(False{}, v, c2, e, fs))
    case Cd.Code.split{+d, +a, +c2}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), v => Cd.Step.split(d, v, c2, e, fs), fs, +v => mv.split(False{}, d, v, c2, e, fs))
    case Cd.Code.unpair{+a, +c2}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), v => Cd.Step.unpair(v, c2, e, fs), fs, +v => mv.unpair(False{}, v, c2, e, fs))
    case Cd.Code.data{+a, +c2}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), fs, +v => mv.if(False{}, Cd.Val.is_data(v), c2, e, fs))
    case Cd.Code.mat{+a, +k, +h, +m}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), v => Cd.Step.mat(v, k, h, m, e, fs), fs, +v => mv.mat(False{}, v, k, h, m, e, fs))
    case Cd.Code.case{+a, +k, +n, +h, +m}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), v => Cd.Step.case(v, k, n, h, m, e, fs), fs, +v => mv.case(False{}, v, k, n, h, m, e, fs))
    case Cd.Code.rfl{+a, +c2}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), fs, +v => mv.rfl(False{}, v, c2, e, fs))
    case Cd.Code.min{+a, +b}:
      mv.with2(True{}, Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.min(x, y, fs), fs, +x => +y => mv.min(True{}, {==}, x, y, fs))
    case Cd.Code.cut{+as, +c2}:
      mv.with(False{}, Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, vs, fs}}, fs, +vs => mv.at(False{}, c2, vs, fs))
    case Cd.Code.more{+a, +h, +m}:
      mv.with(False{}, Cd.Atom.val(ds, e, a), v => Cd.Step.more(v, h, m, e, fs), fs, +v => mv.more(False{}, v, h, m, e, fs))
    case Cd.Code.stuck{}:
      Move.stuck{{==}}

# A frame that waits
# ------------------

def On(c: Cd.Code, e: Cd.Val, top: Fs(), f: Cd.Frame, rest: Fs()) -> Cd.Step:
  Cd.Step.next{Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})}}

# after j steps from s
type Fate<-kd: List<&2, Cd.Def>, -j: Nat, -s: Cd.Step, -f: Cd.Frame, -rest: Fs()> is Data:
  # the frame f got the value v
  Fate.got{i: Nat, v: Cd.Val, q: {Cd.State.run(i, kd, s) == Cd.Step.ret(v, Con{f, rest}) : Cd.Step}}
  # f still waits
  Fate.on{c: Cd.Code, e: Cd.Val, top: Fs(), q: {Cd.State.run(j, kd, s) == On(c, e, top, f, rest) : Cd.Step}}
  Fate.stuck{q: {Cd.State.run(j, kd, s) == Cd.Step.stuck{} : Cd.Step}}
  Fate.wrong{q: {Cd.State.run(j, kd, s) == Cd.Step.wrong{} : Cd.Step}}

def fate.next(-kd: List<&2, Cd.Def>, -j: Nat, -t: Cd.State, -f: Cd.Frame, -rest: Fs(), r: Fate<kd, j, Cd.State.step(kd, t), f, rest>) -> Fate<kd, 1n+j, Cd.Step.next{t}, f, rest>:
  match r:
    case Fate.got{i, v, q}:
      Fate.got{1n+i, v, q}
    case Fate.on{c, e, top, q}:
      Fate.on{c, e, top, q}
    case Fate.stuck{q}:
      Fate.stuck{q}
    case Fate.wrong{q}:
      Fate.wrong{q}

def fate.eq(-kd: List<&2, Cd.Def>, -j: Nat, -s: Cd.Step, -t: Cd.Step, -f: Cd.Frame, -rest: Fs(), e: {s == t : Cd.Step}, r: Fate<kd, j, t, f, rest>) -> Fate<kd, j, s, f, rest>:
  %Equal.sym(Cd.Step, s, t, e) : Fate<kd, j, _, f, rest>
  r

def run.stuck(j: Nat, -kd: List<&2, Cd.Def>) -> {Cd.State.run(j, kd, Cd.Step.stuck{}) == Cd.Step.stuck{} : Cd.Step}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run.wrong(j: Nat, -kd: List<&2, Cd.Def>) -> {Cd.State.run(j, kd, Cd.Step.wrong{}) == Cd.Step.wrong{} : Cd.Step}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Later(-kd: List<&2, Cd.Def>, -j: Nat, -f: Cd.Frame, -rest: Fs()) -> Type:
  @+c: Cd.Code -> @+e: Cd.Val -> @+top: Fs() -> Fate<kd, j, On(c, e, top, f, rest), f, rest>

def fate.ret(top: Fs(), +v: Cd.Val, -kd: List<&2, Cd.Def>, -j: Nat, +f: Cd.Frame, +rest: Fs(), ih: Later(kd, j, f, rest)) -> Fate<kd, j, Cd.Step.ret(v, List.append(&2, Cd.Frame, top, Con{f, rest})), f, rest>:
  match top:
    case Nil{}:
      Fate.got{0n, v, {==}}
    case Con{Cd.Frame{+a, +b}, +more}:
      ih(a, Cd.Val.snoc(b, v), more)

def fate.of(-g: Bool, -s: Cd.Step, +top: Fs(), +kd: List<&2, Cd.Def>, +j: Nat, +f: Cd.Frame, +rest: Fs(), m: Move<s, List.append(&2, Cd.Frame, top, Con{f, rest}), g>, ih: Later(kd, j, f, rest)) -> Fate<kd, j, s, f, rest>:
  match m:
    case Move.on{+c, +e, +gs, q}:
      fate.eq(kd, j, s, On(c, e, List.append(&2, Cd.Frame, gs, top), f, rest), f, rest,
        (%app.app(gs, top, Con{f, rest}) : {s == Cd.Step.next{Cd.State{c, e, _}} : Cd.Step}; q), ih(c, e, List.append(&2, Cd.Frame, gs, top)))
    case Move.ret{+v, q, _}:
      fate.eq(kd, j, s, Cd.Step.ret(v, List.append(&2, Cd.Frame, top, Con{f, rest})), f, rest, q, fate.ret(top, v, kd, j, f, rest, ih))
    case Move.stuck{q}:
      fate.eq(kd, j, s, Cd.Step.stuck{}, f, rest, q, Fate.stuck{run.stuck(j, kd)})
    case Move.wrong{q}:
      fate.eq(kd, j, s, Cd.Step.wrong{}, f, rest, q, Fate.wrong{run.wrong(j, kd)})

# FACT
def fate(j: Nat, +kd: List<&2, Cd.Def>, +f: Cd.Frame, +rest: Fs(), +c: Cd.Code, +e: Cd.Val, +top: Fs()) -> Fate<kd, j, On(c, e, top, f, rest), f, rest>:
  match j:
    case 0n:
      Fate.on{c, e, top, {==}}
    case 1n+(+i):
      fate.next(kd, i, Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})}, f, rest,
        fate.of(Code.gives(kd, e, c), Cd.State.step(kd, Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})}), top, kd, i, f, rest, move(kd, c, e, List.append(&2, Cd.Frame, top, Con{f, rest})), +c2 => +e2 => +top2 => fate(i, kd, f, rest, c2, e2, top2)))
