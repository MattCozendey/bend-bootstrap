# A step does not look at the frames below its call
# =================================================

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
import ./terms.bend as Te
import ./acts.bend as Ac

# what a step does that can leave its block. js: the frames of the call that are left
type Out is Data:
  Out.on{c: Fl.Code, e: Fl.Val, js: List<&2, Fl.Frame>}
  Out.back{y: Fl.Val}
  Out.stuck{}
  Out.wrong{}

def Below(js: Ac.Fs(), f: Fl.Frame, fs: Ac.Fs()) -> Ac.Fs():
  List.append(&2, Fl.Frame, js, Con{f, fs})

def Out.step(+bs: List<&2, Fl.Block>, o: Out, f: Fl.Frame, fs: Ac.Fs()) -> Fl.Step:
  match o:
    case Out.on{c, e, js}:
      Fl.Step.next{Fl.State{c, e, Below(js, f, fs)}}
    case Out.back{y}:
      Fl.Step.ret(bs, y, Con{f, fs})
    case Out.stuck{}:
      Fl.Step.stuck{}
    case Out.wrong{}:
      Fl.Step.wrong{}

# k does the same whatever frames are below js
def Outs(+bs: List<&2, Fl.Block>, +js: Ac.Fs(), -k: Ac.Fs() -> Fl.Step) -> Type:
  Sigma<Out, o => (@+f: Fl.Frame -> @+fs: Ac.Fs() -> {k(Below(js, f, fs)) == Out.step(bs, o, f, fs) : Fl.Step})>

def on(+bs: List<&2, Fl.Block>, +js: Ac.Fs(), +c: Fl.Code, +e: Fl.Val) -> Outs(bs, js, fs => Fl.Step.next{Fl.State{c, e, fs}}):
  (Out.on{c, e, js}, +f => +fs => {==})

def stuck(+bs: List<&2, Fl.Block>, +js: Ac.Fs()) -> Outs(bs, js, fs => Fl.Step.stuck{}):
  (Out.stuck{}, +f => +fs => {==})

def wrong(+bs: List<&2, Fl.Block>, +js: Ac.Fs()) -> Outs(bs, js, fs => Fl.Step.wrong{}):
  (Out.wrong{}, +f => +fs => {==})

def start.outs(b: Bool, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), +c: Fl.Code, +e: Fl.Val) -> Outs(bs, js, fs => Fl.Step.start(b, c, e, fs)):
  match b:
    case True{}:
      on(bs, js, c, e)
    case False{}:
      wrong(bs, js)

def enter.outs(b: Maybe<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), +w: Fl.Way, +vs: Fl.Val) -> Outs(bs, js, fs => Fl.Step.enter(b, w, vs, fs)):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start.outs(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), bs, js, c, vs)
    case None{}:
      wrong(bs, js)

def ret.outs(+bs: List<&2, Fl.Block>, js: Ac.Fs(), +v: Fl.Val) -> Outs(bs, js, fs => Fl.Step.ret(bs, v, fs)):
  match js:
    case Nil{}:
      (Out.back{v}, +f => +fs => {==})
    case Con{Fl.Frame{+g, +vs}, +rest}:
      enter.outs(Fl.Block.find(bs, g), bs, rest, Fl.Way.frame{}, Fl.Val.con{v, vs})

def pair.outs(b: Bool, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), +q: Bk.Quan, +x: Fl.Val, +y: Fl.Val) -> Outs(bs, js, fs => Fl.Step.eval.pair(b, q, x, y, fs)):
  match b:
    case True{}:
      (Out.on{Fl.Code.eval{Fl.Atom.loc{0n}}, A.One(y), Con{Fl.Frame{Fl.Rt.pair_b(q), A.One(x)}, js}}, +f => +fs => {==})
    case False{}:
      (Out.on{Fl.Code.eval{Fl.Atom.loc{0n}}, A.One(x), Con{Fl.Frame{Fl.Rt.pair_a(q), A.One(y)}, js}}, +f => +fs => {==})

def two.outs(t: Maybe<&2, Fl.Two>, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), +v: Fl.Val) -> Outs(bs, js, fs => Fl.Step.eval.two(bs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +x, +y}}:
      pair.outs(Cd.Quan.is_dead(q), bs, js, q, x, y)
    case None{}:
      ret.outs(bs, js, v)

def eval.outs(b: Bool, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), +v: Fl.Val) -> Outs(bs, js, fs => Fl.Step.eval.if(b, bs, v, fs)):
  match b:
    case True{}:
      ret.outs(bs, js, v)
    case False{}:
      V.val.at.f(10n, Ac.Fs() -> Fl.Step, v, u => fs => Fl.Step.eval.if(False{}, bs, u, fs), u => fs => Fl.Step.eval.two(bs, Fl.Val.two(u), u, fs), _ => r => Outs(bs, js, r),
        u => two.outs(Fl.Val.two(u), bs, js, u), {==}, g => vs => enter.outs(Fl.Block.find(bs, g), bs, js, Fl.Way.exp{}, vs))

def app.if.outs(b: Bool, ok: Bool, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), +c: Fl.Code, +vs: Fl.Val) -> Outs(bs, js, fs => Fl.Step.app.if(b, ok, c, vs, fs)):
  match b:
    case True{}:
      start.outs(ok, bs, js, c, vs)
    case False{}:
      stuck(bs, js)

def app.enter.outs(b: Maybe<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), +d: Bool, +vs: Fl.Val) -> Outs(bs, js, fs => Fl.Step.app.enter(b, d, vs, fs)):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      app.if.outs(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), bs, js, c, vs)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      wrong(bs, js)
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      wrong(bs, js)
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      wrong(bs, js)
    case None{}:
      wrong(bs, js)

def app.outs(+bs: List<&2, Fl.Block>, +js: Ac.Fs(), +d: Bool, f: Fl.Val, +x: Fl.Val) -> Outs(bs, js, fs => Fl.Step.app(bs, d, f, x, fs)):
  V.val.at.f(9n, Ac.Fs() -> Fl.Step, f, u => fs => Fl.Step.app(bs, d, u, x, fs), _ => fs => Fl.Step.stuck{}, _ => r => Outs(bs, js, r), _ => stuck(bs, js), {==},
    g => vs => app.enter.outs(Fl.Block.find(bs, g), bs, js, d, Fl.Val.con{x, vs}))

# the frames js2 and k on them are what k does on js with one more frame or none
def Rests(+js: Ac.Fs(), -k: Ac.Fs() -> Ac.Fs()) -> Type:
  Sigma<List<&2, Fl.Frame>, js2 => (@+f: Fl.Frame -> @+fs: Ac.Fs() -> {k(Below(js, f, fs)) == Below(js2, f, fs) : Ac.Fs()})>

def rest.outs(xs: Fl.Val, +js: Ac.Fs(), +t: Bool) -> Rests(js, fs => Fl.Step.apply.rest(t, xs, fs)):
  V.val.at.f(11n, Ac.Fs() -> Ac.Fs(), xs, u => fs => Fl.Step.apply.rest(t, u, fs), u => fs => Con{Fl.Frame{Fl.Rt.apply(t), A.One(u)}, fs}, _ => r => Rests(js, r),
    u => (Con{Fl.Frame{Fl.Rt.apply(t), A.One(u)}, js}, +f => +fs => {==}), {==}, (js, +f => +fs => {==}))

def apply.if.outs(dead: Bool, t: Bool, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), +f: Fl.Val, +x: Fl.Val) -> Outs(bs, js, fs => Fl.Step.apply.if(dead, t, bs, f, x, fs)):
  match dead t:
    case True{} True{}:
      app.outs(bs, js, True{}, f, x)
    case True{} False{}:
      app.outs(bs, js, True{}, f, x)
    case False{} False{}:
      app.outs(bs, js, False{}, f, x)
    case False{} True{}:
      (Out.on{Fl.Code.eval{Fl.Atom.loc{0n}}, A.One(x), Con{Fl.Frame{Fl.Rt.app(), A.One(f)}, js}}, +g => +fs => {==})

def over.go(+bs: List<&2, Fl.Block>, +js: Ac.Fs(), +js2: Ac.Fs(), -r: Ac.Fs() -> Ac.Fs(), -k: Ac.Fs() -> Fl.Step,
  g: @+f: Fl.Frame -> @+fs: Ac.Fs() -> {r(Below(js, f, fs)) == Below(js2, f, fs) : Ac.Fs()}, h: Outs(bs, js2, k)) -> Outs(bs, js, fs => k(r(fs))):
  (o, h2) = h
  (o, +f => +fs => (%Equal.sym(Ac.Fs(), r(Below(js, f, fs)), Below(js2, f, fs), g(f, fs)) : {k(_) == Out.step(bs, o, f, fs) : Fl.Step}; h2(f, fs)))

# k after r. k is one for all frames that r can leave
def over(+bs: List<&2, Fl.Block>, +js: Ac.Fs(), -r: Ac.Fs() -> Ac.Fs(), -k: Ac.Fs() -> Fl.Step, g: Rests(js, r), h: @+js2: Ac.Fs() -> Outs(bs, js2, k)) -> Outs(bs, js, fs => k(r(fs))):
  (+js2, g2) = g
  over.go(bs, js, js2, r, k, g2, h(js2))

def apply.outs(+bs: List<&2, Fl.Block>, +js: Ac.Fs(), +t: Bool, +f: Fl.Val, xs: Fl.Val) -> Outs(bs, js, fs => Fl.Step.apply(bs, t, f, xs, fs)):
  V.val.at.f2(11n, 12n, Ac.Fs() -> Fl.Step, xs, u => fs => Fl.Step.apply(bs, t, f, u, fs), _ => fs => Fl.Step.wrong{}, _ => r => Outs(bs, js, r), _ => wrong(bs, js), {==},
    ret.outs(bs, js, f),
    a => b => V.val.at.f(0n, Ac.Fs() -> Fl.Step, a, u => fs => Fl.Step.apply(bs, t, f, Fl.Val.con{u, b}, fs), _ => fs => Fl.Step.wrong{}, _ => r => Outs(bs, js, r), _ => wrong(bs, js), {==},
      q => V.val.at.f(12n, Ac.Fs() -> Fl.Step, b, u => fs => Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, u}, fs), _ => fs => Fl.Step.wrong{}, _ => r => Outs(bs, js, r), _ => wrong(bs, js), {==},
        x => rest => over(bs, js, fs => Fl.Step.apply.rest(t, rest, fs), fs => Fl.Step.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, fs), rest.outs(rest, js, t),
          +js2 => apply.if.outs(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, js2, f, x)))))

def meet.outs(i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>, +bs: List<&2, Fl.Block>, +js: Ac.Fs()) -> Outs(bs, js, fs => Fl.Step.min.of(El.Eval.meet.of(i, j), bs, fs)):
  match i j:
    case Some{+p} Some{+q}:
      ret.outs(bs, js, Fl.Val.lab{El.Quan.name(El.Quan.min(p, q))})
    case Some{_} None{}:
      stuck(bs, js)
    case None{} Some{_}:
      stuck(bs, js)
    case None{} None{}:
      stuck(bs, js)

def min.outs(+bs: List<&2, Fl.Block>, +js: Ac.Fs(), a: Fl.Val, +b: Fl.Val) -> Outs(bs, js, fs => Fl.Step.min(a, b, bs, fs)):
  V.val.at.f(0n, Ac.Fs() -> Fl.Step, a, u => fs => Fl.Step.min(u, b, bs, fs), _ => fs => Fl.Step.stuck{}, _ => r => Outs(bs, js, r), _ => stuck(bs, js), {==},
    i => V.val.at.f(0n, Ac.Fs() -> Fl.Step, b, u => fs => Fl.Step.min(Fl.Val.lab{i}, u, bs, fs), _ => fs => Fl.Step.stuck{}, _ => r => Outs(bs, js, r), _ => stuck(bs, js), {==},
      j => meet.outs(El.Quan.read(i), El.Quan.read(j), bs, js)))

# Values that are there
# ---------------------

def gate.outs(b: Bool, +bs: List<&2, Fl.Block>, +js: Ac.Fs(), -k: Ac.Fs() -> Fl.Step, h: Outs(bs, js, k)) -> Outs(bs, js, fs => Ac.Gate(b, k(fs))):
  match b:
    case True{}:
      h
    case False{}:
      wrong(bs, js)

def with.outs(m: A.MV(), +bs: List<&2, Fl.Block>, +js: Ac.Fs(), -k: Fl.Val -> Ac.Fs() -> Fl.Step, h: @+v: Fl.Val -> Outs(bs, js, k(v))) -> Outs(bs, js, fs => Fl.Step.with(m, v => k(v, fs))):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      wrong(bs, js)

def with2.outs(m: A.MV(), n: A.MV(), +bs: List<&2, Fl.Block>, +js: Ac.Fs(), -k: Fl.Val -> Fl.Val -> Ac.Fs() -> Fl.Step, h: @+v: Fl.Val -> @+w: Fl.Val -> Outs(bs, js, k(v, w))) ->
  Outs(bs, js, fs => Fl.Step.with2(m, n, v => w => k(v, w, fs))):
  match m n:
    case Some{+v} Some{+w}:
      h(v, w)
    case Some{_} None{}:
      wrong(bs, js)
    case None{} Some{_}:
      wrong(bs, js)
    case None{} None{}:
      wrong(bs, js)

# c leaves its block, and does the same for all environments that are like e0 and all frames below js
def Leaves(+bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs()) -> Type:
  Sigma<Out, o => (@+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Below(js, f, fs)}) == Out.step(bs, o, f, fs) : Fl.Step})>

def leave(+bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e0: Fl.Val, +js: Ac.Fs(), -k: Ac.Fs() -> Fl.Step, h: Outs(bs, js, k),
  g: @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Below(js, f, fs)}) == k(Below(js, f, fs)) : Fl.Step}) -> Leaves(bs, c, hs, e0, js):
  (o, h2) = h
  (o, +e => s => +f => +fs => Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{c, e, Below(js, f, fs)}), k(Below(js, f, fs)), Out.step(bs, o, f, fs), g(e, s, f, fs), h2(f, fs)))

def ret.fine(js: Ac.Fs(), -e: Fl.Val, -a: Fl.Atom, -f: Fl.Frame, -fs: Ac.Fs()) -> {Fl.Ret.is_fine(e, a, Below(js, f, fs)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def one.leaves(+bs: List<&2, Fl.Block>, -c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), +a: Fl.Atom, fine: A.MV() -> Bool, -k: Fl.Val -> Ac.Fs() -> Fl.Step, +t: A.T(Nc.Atom.is_there(a, hs)),
  h: @+v: Fl.Val -> Outs(bs, js, k(v)),
  g: @+e: Fl.Val -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Below(js, f, fs)}) == Ac.Gate(fine(Fl.Atom.val(e, a)), Fl.Step.with(Fl.Atom.val(e, a), v => k(v, Below(js, f, fs)))) : Fl.Step}) ->
  Leaves(bs, c, hs, e0, js):
  leave(bs, c, hs, e0, js, fs => Ac.Gate(fine(Fl.Atom.val(e0, a)), Fl.Step.with(Fl.Atom.val(e0, a), v => k(v, fs))),
    gate.outs(fine(Fl.Atom.val(e0, a)), bs, js, fs => Fl.Step.with(Fl.Atom.val(e0, a), v => k(v, fs)), with.outs(Fl.Atom.val(e0, a), bs, js, k, h)),
    +e => s => +f => +fs => (%Ac.atom.back(hs, e0, e, a, s, t) :
      {Fl.State.step(bs, Fl.State{c, e, Below(js, f, fs)}) == Ac.Gate(fine(_), Fl.Step.with(_, v => k(v, Below(js, f, fs)))) : Fl.Step}; g(e, f, fs)))

def two.step(-bs: List<&2, Fl.Block>, -c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val, +e: Fl.Val, +a: Fl.Atom, +b: Fl.Atom, -fine: A.MV() -> A.MV() -> Bool, -k: Fl.Val -> Fl.Val -> Fl.Step, -gs: Ac.Fs(),
  +s: A.Same(hs, e0, e), ta: A.T(Nc.Atom.is_there(a, hs)), tb: A.T(Nc.Atom.is_there(b, hs)),
  g: {Fl.State.step(bs, Fl.State{c, e, gs}) == Ac.Gate(fine(Fl.Atom.val(e, a), Fl.Atom.val(e, b)), Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), v => w => k(v, w))) : Fl.Step}) ->
  {Fl.State.step(bs, Fl.State{c, e, gs}) == Ac.Gate(fine(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b)), Fl.Step.with2(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), v => w => k(v, w))) : Fl.Step}:
  %Ac.atom.back(hs, e0, e, a, s, ta) : {Fl.State.step(bs, Fl.State{c, e, gs}) == Ac.Gate(fine(_, Fl.Atom.val(e0, b)), Fl.Step.with2(_, Fl.Atom.val(e0, b), v => w => k(v, w))) : Fl.Step}
  %Ac.atom.back(hs, e0, e, b, s, tb) : {Fl.State.step(bs, Fl.State{c, e, gs}) == Ac.Gate(fine(Fl.Atom.val(e, a), _), Fl.Step.with2(Fl.Atom.val(e, a), _, v => w => k(v, w))) : Fl.Step}
  g

def two.leaves(+bs: List<&2, Fl.Block>, -c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), +a: Fl.Atom, +b: Fl.Atom, fine: A.MV() -> A.MV() -> Bool, -k: Fl.Val -> Fl.Val -> Ac.Fs() -> Fl.Step,
  +t: A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs)), h: @+v: Fl.Val -> @+w: Fl.Val -> Outs(bs, js, k(v, w)),
  g: @+e: Fl.Val -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Below(js, f, fs)}) ==
    Ac.Gate(fine(Fl.Atom.val(e, a), Fl.Atom.val(e, b)), Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), v => w => k(v, w, Below(js, f, fs)))) : Fl.Step}) ->
  Leaves(bs, c, hs, e0, js):
  leave(bs, c, hs, e0, js, fs => Ac.Gate(fine(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b)), Fl.Step.with2(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), v => w => k(v, w, fs))),
    gate.outs(fine(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b)), bs, js, fs => Fl.Step.with2(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), v => w => k(v, w, fs)),
      with2.outs(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), bs, js, k, h)),
    +e => s => +f => +fs => two.step(bs, c, hs, e0, e, a, b, fine, v => w => k(v, w, Below(js, f, fs)), Below(js, f, fs), s,
      K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t), K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t), g(e, f, fs)))

def ret.step(+bs: List<&2, Fl.Block>, +a: Fl.Atom, +js: Ac.Fs(), +e: Fl.Val, +f: Fl.Frame, +fs: Ac.Fs()) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, Below(js, f, fs)}) == Ac.Gate(True{}, Fl.Step.with(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, Below(js, f, fs)))) : Fl.Step}:
  %ret.fine(js, e, a, f, fs) : {Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, Below(js, f, fs)}) == Ac.Gate(_, Fl.Step.with(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, Below(js, f, fs)))) : Fl.Step}
  Ac.step.gate(bs, Fl.State{Fl.Code.ret{a}, e, Below(js, f, fs)})

def jump.leaves(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +t: A.T(Nc.Atoms.are_there(as, hs))) -> Leaves(bs, Fl.Code.jump{g, as}, hs, e0, js):
  leave(bs, Fl.Code.jump{g, as}, hs, e0, js, fs => Fl.Step.with(Fl.Atom.vals(e0, as), vs => Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, vs, fs)),
    with.outs(Fl.Atom.vals(e0, as), bs, js, vs => fs => Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, vs, fs), +vs => enter.outs(Fl.Block.find(bs, g), bs, js, Fl.Way.run{}, vs)),
    +e => s => +f => +fs => Equal.cong(A.MV(), Fl.Step, m => Fl.Step.with(m, vs => Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, vs, Below(js, f, fs))), Fl.Atom.vals(e, as), Fl.Atom.vals(e0, as),
      Equal.sym(A.MV(), Fl.Atom.vals(e0, as), Fl.Atom.vals(e, as), Te.atoms.same(hs, e0, e, as, s, t))))

def Leaver(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.ret{_}:
      True{}
    case Fl.Code.eval{_}:
      True{}
    case Fl.Code.app{_, _, _}:
      True{}
    case Fl.Code.apply{_, _, _}:
      True{}
    case Fl.Code.jump{_, _}:
      True{}
    case Fl.Code.min{_, _}:
      True{}
    case Fl.Code.stuck{}:
      True{}
    case _:
      False{}

def ret.leaves(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), +a: Fl.Atom, +t: A.T(Nc.Atom.is_there(a, hs))) -> Leaves(bs, Fl.Code.ret{a}, hs, e0, js):
  one.leaves(bs, Fl.Code.ret{a}, hs, e0, js, a, m => Ac.Yes(m), v => fs => Fl.Step.ret(bs, v, fs), t, +v => ret.outs(bs, js, v), +e => +f => +fs => ret.step(bs, a, js, e, f, fs))

def eval.leaves(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), +a: Fl.Atom, +t: A.T(Nc.Atom.is_there(a, hs))) -> Leaves(bs, Fl.Code.eval{a}, hs, e0, js):
  one.leaves(bs, Fl.Code.eval{a}, hs, e0, js, a, m => Te.May.term(m), v => fs => Fl.Step.eval(bs, v, fs), t, +v => eval.outs(Fl.Val.is_data(v), bs, js, v),
    +e => +f => +fs => Ac.step.gate(bs, Fl.State{Fl.Code.eval{a}, e, Below(js, f, fs)}))

def app.leaves(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), +d: Bool, +a: Fl.Atom, +b: Fl.Atom, +t: A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs))) ->
  Leaves(bs, Fl.Code.app{d, a, b}, hs, e0, js):
  two.leaves(bs, Fl.Code.app{d, a, b}, hs, e0, js, a, b, m => _ => Te.May.term(m), v => w => fs => Fl.Step.app(bs, d, v, w, fs), t, +v => +w => app.outs(bs, js, d, v, w),
    +e => +f => +fs => Ac.step.gate(bs, Fl.State{Fl.Code.app{d, a, b}, e, Below(js, f, fs)}))

def apply.leaves(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), +d: Bool, +a: Fl.Atom, +b: Fl.Atom, +t: A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs))) ->
  Leaves(bs, Fl.Code.apply{d, a, b}, hs, e0, js):
  two.leaves(bs, Fl.Code.apply{d, a, b}, hs, e0, js, a, b, m => _ => Te.May.term(m), v => w => fs => Fl.Step.apply(bs, d, v, w, fs), t, +v => +w => apply.outs(bs, js, d, v, w),
    +e => +f => +fs => Ac.step.gate(bs, Fl.State{Fl.Code.apply{d, a, b}, e, Below(js, f, fs)}))

def min.leaves(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), +a: Fl.Atom, +b: Fl.Atom, +t: A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs))) ->
  Leaves(bs, Fl.Code.min{a, b}, hs, e0, js):
  two.leaves(bs, Fl.Code.min{a, b}, hs, e0, js, a, b, m => n => Te.May.term(m) && Te.May.term(n), v => w => fs => Fl.Step.min(v, w, bs, fs), t, +v => +w => min.outs(bs, js, v, w),
    +e => +f => +fs => Ac.step.gate(bs, Fl.State{Fl.Code.min{a, b}, e, Below(js, f, fs)}))
