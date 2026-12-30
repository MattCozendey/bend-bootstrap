# Both calls of a fork are needed
# ===============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Select/proofs/run_flow.bend as Rf
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./terms.bend as Te
import ./acts.bend as Ac
import ./scan.bend as Sc
import ./one.bend as On
import ./walk.bend as Wa
import ./reach.bend as Re

# B uses no hole
# --------------

def Free(b: Nc.Beside) -> Data:
  match b:
    case Nc.Beside{c, _, +hs, _, _, _}:
      Ac.Sees(c, hs)

def with.free(ok: Bool, m: A.MV(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +b: Nc.Beside, p: {Re.Is.b(d, e, hs) == ok : Bool},
  h: {Nc.Beside.with(ok, m, g, as, d, e, hs, js) == Some{b} : Wa.MB()}) -> Free(b):
  match ok m:
    case True{} Some{+ws}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, e, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, b, h) : Free(_)
      Sc.scan.sees(d, hs, Fl.Val.length(e), Nil{}, Sc.beside.there(Nc.Code.scan(d, Fl.Val.length(e), hs, Nil{}), p))
    case True{} None{}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case False{} Some{_}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case False{} None{}:
      K.none.some(Nc.Beside, Free(b), b, h)

def here.free(c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +b: Nc.Beside, h: {Nc.Beside.here(c, e, hs, js) == Some{b} : Wa.MB()}) -> Free(b):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      with.free(Re.Is.b(d, e, hs), Fl.Atom.vals(e, as), g, as, d, e, hs, js, b, {==}, h)
    case Fl.Code.op{_, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.open{_, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.split{_, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.unpair{_, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.pair{_, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.data{_, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.rfl{_, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.norm{_, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.more{_, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.len{_, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.ret{_}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.eval{_}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.app{_, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.jump{_, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.min{_, _}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case Fl.Code.stuck{}:
      K.none.some(Nc.Beside, Free(b), b, h)

def or.free(m: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> Wa.MB(), +b: Nc.Beside, f: {m == Some{b} : Wa.MB()} -> Free(b), g: @+k: Nc.Holes() -> {more(k) == Some{b} : Wa.MB()} -> Free(b),
  h: {Nc.Beside.or(m, hs, more) == Some{b} : Wa.MB()}) -> Free(b):
  match m hs:
    case Some{+x} Some{_}:
      f(h)
    case Some{+x} None{}:
      f(h)
    case None{} Some{+k}:
      g(k, h)
    case None{} None{}:
      K.none.some(Nc.Beside, Free(b), b, h)

def find.free(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Nc.Holes(), +b: Nc.Beside, h: {Nc.Beside.find(k, bs, s, hs) == Some{b} : Wa.MB()}) -> Free(b):
  match k s:
    case 0n _:
      K.none.some(Nc.Beside, Free(b), b, h)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      or.free(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs3), b,
        p => here.free(c, e, hs, js, b, p), +hs3 => p => find.free(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs3, b, p), h)
    case 1n+_ Fl.Step.done{_}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case 1n+_ Fl.Step.stuck{}:
      K.none.some(Nc.Beside, Free(b), b, h)
    case 1n+_ Fl.Step.wrong{}:
      K.none.some(Nc.Beside, Free(b), b, h)

# B is one call
# -------------

def one.alike(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Fl.Frame, +gs: Nc.Holes(), +js: Ac.Fs(), o: On.One(bs, n, c, e, hs, Nil{})) ->
  Sigma<Nat, m => Sigma<Nc.Stage, h => {Nc.Stage.is_after(h, m, n) == True{} : Bool} &
    (@+u: Fl.Val -> Nc.Alike(hs, e, u) -> @+f: Fl.Frame -> @+fs: Ac.Fs() ->
      Nc.Stage.holds(h, bs, Con{f, fs}, Fl.State.run(m, bs, Nc.Beside.start(Nc.Beside{c, e, hs, g, gs, js}, u, Con{f, fs}))))>>:
  (+m, (+h, (a, r))) = o
  (m, (h, (a, +u => s => +f => +fs => r(u, A.same.of(hs, e, u, s), f, fs))))

def is.one(+bs: List<&2, Fl.Block>, b: Nc.Beside, +q: Free(b)) -> Nc.Beside.is_one(bs, b):
  match b:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      +n => one.alike(bs, n, c, e, hs, g, gs, js, On.one(bs, n, c, e, hs, Nil{}, q))

# The value of B
# --------------

def stage.steps(-bs: List<&2, Fl.Block>, -n: Nat, -c: Fl.Code, -e: Fl.Val, -hs: Nc.Holes(), -js: Ac.Fs(), o: On.One(bs, n, c, e, hs, js)) -> Nat:
  (m, _) = o
  m

def stage.of(-bs: List<&2, Fl.Block>, -n: Nat, -c: Fl.Code, -e: Fl.Val, -hs: Nc.Holes(), -js: Ac.Fs(), o: On.One(bs, n, c, e, hs, js)) -> Nc.Stage:
  (_, r) = o
  (h, _) = r
  h

def stage.after(-bs: List<&2, Fl.Block>, -n: Nat, -c: Fl.Code, -e: Fl.Val, -hs: Nc.Holes(), -js: Ac.Fs(), o: On.One(bs, n, c, e, hs, js)) ->
  A.T(Nc.Stage.is_after(stage.of(bs, n, c, e, hs, js, o), stage.steps(bs, n, c, e, hs, js, o), n)):
  (_, r) = o
  (_, q) = r
  (a, _) = q
  a

def stage.at(-bs: List<&2, Fl.Block>, -n: Nat, -c: Fl.Code, -e: Fl.Val, -hs: Nc.Holes(), -js: Ac.Fs(), o: On.One(bs, n, c, e, hs, js), +u: Fl.Val, s: A.Same(hs, e, u), +f: Fl.Frame, +fs: Ac.Fs()) ->
  Nc.Stage.holds(stage.of(bs, n, c, e, hs, js, o), bs, Con{f, fs}, Fl.State.run(stage.steps(bs, n, c, e, hs, js, o), bs, Wa.St(c, u, Wa.On(js, Con{f, fs})))):
  (_, r) = o
  (_, q) = r
  (_, g) = q
  g(u, s, f, fs)

# two runs that meet after m steps are one from there on
def run.met(+m: Nat, +n: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +t: Fl.Step, +z: Fl.Step, l: A.T(Nat.is_le(m, n)), e: {Fl.State.run(m, bs, s) == Fl.State.run(m, bs, t) : Fl.Step},
  h: {Fl.State.run(n, bs, s) == z : Fl.Step}) -> {Fl.State.run(n, bs, t) == z : Fl.Step}:
  +q = K.le.sub(m, n, l)
  +i = Nat.sub(n, m)
  %q : {Fl.State.run(_, bs, t) == z : Fl.Step}
  %Equal.sym(Fl.Step, Fl.State.run(Nat.add(m, i), bs, t), Fl.State.run(i, bs, Fl.State.run(m, bs, t)), Rf.run.add(m, i, bs, t)) : {_ == z : Fl.Step}
  %e : {Fl.State.run(i, bs, _) == z : Fl.Step}
  %Rf.run.add(m, i, bs, s) : {_ == z : Fl.Step}
  %Equal.sym(Nat, Nat.add(m, i), n, q) : {Fl.State.run(_, bs, s) == z : Fl.Step}
  h

def Frames(s: Fl.Step) -> Ac.Fs():
  match s:
    case Fl.Step.next{Fl.State{_, _, fs}}:
      fs
    case _:
      Nil{}

def Runs(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

# frames with something on top are more
def not.less(-G: Type, +js: Ac.Fs(), +g: Fl.Frame, +fs: Ac.Fs(), h: {Wa.On(js, Con{g, fs}) == fs : Ac.Fs()}) -> G:
  +n = K.len(Fl.Frame, fs)
  +e = Equal.trans(Nat, Nat.add(K.len(Fl.Frame, js), 1n+n), K.len(Fl.Frame, Wa.On(js, Con{g, fs})), n, Equal.sym(Nat, K.len(Fl.Frame, Wa.On(js, Con{g, fs})), Nat.add(K.len(Fl.Frame, js), 1n+n), K.len.app(Fl.Frame, js, Con{g, fs})),
    Equal.cong(Ac.Fs(), Nat, l => K.len(Fl.Frame, l), Wa.On(js, Con{g, fs}), fs, h))
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(n, n), False{}, Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)), K.lt.ne(n, n, K.le.lt(n, n, (%e : A.T(Nat.is_le(1n+n, _)); K.le.right(K.len(Fl.Frame, js), 1n+n))))))

def start.leaves(ok: Bool, -G: Type, +c: Fl.Code, +vs: Fl.Val, +fs: Ac.Fs(), +js: Ac.Fs(), +g: Fl.Frame, +c1: Fl.Code, +e1: Fl.Val, h: {Wa.St(c1, e1, Wa.On(js, Con{g, fs})) == Fl.Step.start(ok, c, vs, fs) : Fl.Step}) -> G:
  match ok:
    case True{}:
      not.less(G, js, g, fs, Equal.cong(Fl.Step, Ac.Fs(), s => Frames(s), Wa.St(c1, e1, Wa.On(js, Con{g, fs})), Wa.St(c, vs, fs), h))
    case False{}:
      K.ft(G, Equal.cong(Fl.Step, Bool, s => Runs(s), Wa.St(c1, e1, Wa.On(js, Con{g, fs})), Fl.Step.wrong{}, h))

# after a value came back to g, g does not wait any more
def ret.leaves(b: Maybe<&2, Fl.Block>, -G: Type, +w: Fl.Way, +vs: Fl.Val, +fs: Ac.Fs(), +js: Ac.Fs(), +g: Fl.Frame, +c1: Fl.Code, +e1: Fl.Val, h: {Wa.St(c1, e1, Wa.On(js, Con{g, fs})) == Fl.Step.enter(b, w, vs, fs) : Fl.Step}) -> G:
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start.leaves(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), G, c, vs, fs, js, g, c1, e1, h)
    case None{}:
      K.ft(G, Equal.cong(Fl.Step, Bool, s => Runs(s), Wa.St(c1, e1, Wa.On(js, Con{g, fs})), Fl.Step.wrong{}, h))

def more.not(-G: Type, +bs: List<&2, Fl.Block>, +s: Fl.Step, +y: Fl.Val, g: Fl.Frame, +fs: Ac.Fs(), w: Nc.Stage.holds(Nc.Stage.more{}, bs, Con{g, fs}, s), h: {s == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}) -> G:
  match g:
    case Fl.Frame{+f, +vs}:
      (+c, (+e, (+js, q))) = w
      ret.leaves(Fl.Block.find(bs, f), G, Fl.Way.frame{}, Fl.Val.con{y, vs}, fs, js, Fl.Frame{f, vs}, c, e,
        Equal.trans(Fl.Step, Wa.St(c, e, Wa.On(js, Con{Fl.Frame{f, vs}, fs})), s, Fl.Step.ret(bs, y, Con{Fl.Frame{f, vs}, fs}), Equal.sym(Fl.Step, s, Wa.St(c, e, Wa.On(js, Con{Fl.Frame{f, vs}, fs})), q), h))

def meets(-s: Fl.Step, -t: Fl.Step, -z: Fl.Step, h: {s == z : Fl.Step}, g: {t == z : Fl.Step}) -> {s == t : Fl.Step}:
  Equal.trans(Fl.Step, s, z, t, h, Equal.sym(Fl.Step, t, z, g))

# s and t are the start of B with other values in the holes: what comes back from s comes back from t
def back.both(st: Nc.Stage, +m: Nat, +n: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +t: Fl.Step, +y: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), a: A.T(Nc.Stage.is_after(st, m, n)),
  hs: Nc.Stage.holds(st, bs, Con{g, fs}, Fl.State.run(m, bs, s)), ht: Nc.Stage.holds(st, bs, Con{g, fs}, Fl.State.run(m, bs, t)),
  h: {Fl.State.run(n, bs, s) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}) -> {Fl.State.run(n, bs, t) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}:
  match st:
    case Nc.Stage.more{}:
      more.not({Fl.State.run(n, bs, t) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}, bs, Fl.State.run(m, bs, s), y, g, fs, hs,
        (%Equal.sym(Nat, m, n, K.eq.nat(m, n, a)) : {Fl.State.run(_, bs, s) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}; h))
    case Nc.Stage.back{+z}:
      run.met(m, n, bs, s, t, Fl.Step.ret(bs, y, Con{g, fs}), a, meets(Fl.State.run(m, bs, s), Fl.State.run(m, bs, t), Fl.Step.ret(bs, z, Con{g, fs}), hs, ht), h)
    case Nc.Stage.stuck{}:
      run.met(m, n, bs, s, t, Fl.Step.ret(bs, y, Con{g, fs}), a, meets(Fl.State.run(m, bs, s), Fl.State.run(m, bs, t), Fl.Step.stuck{}, hs, ht), h)
    case Nc.Stage.wrong{}:
      run.met(m, n, bs, s, t, Fl.Step.ret(bs, y, Con{g, fs}), a, meets(Fl.State.run(m, bs, s), Fl.State.run(m, bs, t), Fl.Step.wrong{}, hs, ht), h)

def call.same(+n: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +y: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), +q: Ac.Sees(c, hs), s: A.Same(hs, e, u),
  h: {Fl.State.run(n, bs, Wa.St(c, e, Con{g, fs})) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}) -> {Fl.State.run(n, bs, Wa.St(c, u, Con{g, fs})) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step}:
  back.both(stage.of(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q)), stage.steps(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q)), n, bs, Wa.St(c, e, Con{g, fs}), Wa.St(c, u, Con{g, fs}), y, g, fs,
    stage.after(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q)),
    stage.at(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q), e, A.same.refl(hs, e), g, fs),
    stage.at(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q), u, s, g, fs), h)

# The program needs B
# -------------------

def Reaches(+bs: List<&2, Fl.Block>, +s: Fl.Step, +t: Fl.Step) -> Type:
  Sigma<Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step}>

def chain(+bs: List<&2, Fl.Block>, +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, st: Reaches(bs, s, t), tu: Reaches(bs, t, u)) -> Reaches(bs, s, u):
  (+i, e) = st
  (+j, g) = tu
  (Nat.add(i, j), Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, j), bs, s), Fl.State.run(j, bs, Fl.State.run(i, bs, s)), u,
    Rf.run.add(i, j, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(i, bs, s), t, e) : {Fl.State.run(j, bs, _) == u : Fl.Step}; g)))

def reaches.of(+bs: List<&2, Fl.Block>, +s: Fl.Step, +t: Fl.Step, w: A.Ex(Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step})) -> Reaches(bs, s, t):
  (+n, e) = w
  (n, e)

def gives.back(+bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +y: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs(), +q: Ac.Sees(c, hs), s: A.Same(hs, e, u),
  w: Reaches(bs, Wa.St(c, e, Con{g, fs}), Fl.Step.ret(bs, y, Con{g, fs}))) -> Reaches(bs, Wa.St(c, u, Con{g, fs}), Fl.Step.ret(bs, y, Con{g, fs})):
  (+n, h) = w
  (n, call.same(n, bs, c, e, u, hs, y, g, fs, q, s, h))

# i: where the value of A comes back to the frame f
def needed(+bs: List<&2, Fl.Block>, b: Nc.Beside, r: Nc.Beside, +i: Fl.Step, +fs: Ac.Fs(), +q: Free(b), l: Wa.Like(b, r), +w: A.Ex(Nat, n => {Fl.State.run(n, bs, i) == Wa.Start(r, fs) : Fl.Step})) ->
  Reaches(bs, i, Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs))) &
    (@+y: Fl.Val -> Nc.Beside.gives(bs, b, y) -> Reaches(bs, i, Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)))):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, +js2}:
      (+cd, (_, (_, (_, (+s, _))))) = l
      (reaches.of(bs, i, Wa.St(d, u, Con{Fl.Frame{h, ws}, Wa.On(js2, fs)}), w),
        +y => k => chain(bs, i, Wa.St(d, u, Con{Fl.Frame{h, ws}, Wa.On(js2, fs)}), Fl.Step.ret(bs, y, Con{Fl.Frame{h, ws}, Wa.On(js2, fs)}), reaches.of(bs, i, Wa.St(d, u, Con{Fl.Frame{h, ws}, Wa.On(js2, fs)}), w),
          (%cd : Reaches(bs, Wa.St(_, u, Con{Fl.Frame{h, ws}, Wa.On(js2, fs)}), Fl.Step.ret(bs, y, Con{Fl.Frame{h, ws}, Wa.On(js2, fs)}));
            gives.back(bs, c, e, u, hs, y, Fl.Frame{h, ws}, Wa.On(js2, fs), q, s, k(Fl.Frame{h, ws}, Wa.On(js2, fs))))))

def is.like(b: Nc.Beside, r: Nc.Beside, l: Wa.Like(b, r)) -> Nc.Beside.is_like(b, r):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, _} Nc.Beside{+d, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, _}:
      (p1, (p2, (p3, (p4, (s, s2))))) = l
      (p1, (p2, (p3, (p4, (A.alike.of(hs, e, u, s), A.alike.of(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}, s2))))))

# The start of the frame f
# ------------------------

# the block b starts with e, and so it does with u, on all frames
def Entry(+b: Maybe<&2, Fl.Block>, +e: Fl.Val, +u: Fl.Val) -> Type:
  Sigma<Fl.Code, c => ({Fl.Step.enter(b, Fl.Way.frame{}, e, Nil{}) == Wa.St(c, e, Nil{}) : Fl.Step} & {Fl.Step.enter(b, Fl.Way.frame{}, u, Nil{}) == Wa.St(c, u, Nil{}) : Fl.Step} &
    (@+fs: Ac.Fs() -> {Fl.Step.enter(b, Fl.Way.frame{}, u, fs) == Wa.St(c, u, fs) : Fl.Step}))>

def entry.on(+w: Fl.Way, +n: Nat, +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, l: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, p: A.T(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(e))), +fs: Ac.Fs()) ->
  {Fl.Step.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(u)), c, u, fs) == Wa.St(c, u, fs) : Fl.Step}:
  %l : {Fl.Step.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, _), c, u, fs) == Wa.St(c, u, fs) : Fl.Step}
  %Equal.sym(Bool, Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(e)), True{}, p) : {Fl.Step.start(_, c, u, fs) == Wa.St(c, u, fs) : Fl.Step}
  {==}

def entry.start(ok: Bool, +k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +i: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +l: {Fl.Val.length(e) == Fl.Val.length(u) : Nat},
  +p: {(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(e))) == ok : Bool}, h: {Nc.Beside.find(k, bs, Fl.Step.start(ok, c, e, Nil{}), hs) == Some{b} : Wa.MB()}) ->
  Entry(Some{Fl.Block{i, w, n, c}}, e, u):
  match ok:
    case True{}:
      (c, (entry.on(w, n, c, e, e, {==}, p, Nil{}), (entry.on(w, n, c, e, u, l, p, Nil{}), +fs => entry.on(w, n, c, e, u, l, p, fs))))
    case False{}:
      Wa.not.found(Entry(Some{Fl.Block{i, w, n, c}}, e, u), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(k, bs, hs), h)

def entry(m: Maybe<&2, Fl.Block>, +k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +e: Fl.Val, +u: Fl.Val, +l: {Fl.Val.length(e) == Fl.Val.length(u) : Nat},
  h: {Nc.Beside.find(k, bs, Fl.Step.enter(m, Fl.Way.frame{}, e, Nil{}), hs) == Some{b} : Wa.MB()}) -> Entry(m, e, u):
  match m:
    case Some{Fl.Block{+i, +w, +n, +c}}:
      entry.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(e)), k, bs, hs, b, i, w, n, c, e, u, l, {==}, h)
    case None{}:
      Wa.not.found(Entry(None{}, e, u), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(k, bs, hs), h)

# The law
# -------

def Ends(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val) -> Type:
  Either<Nc.Frame.is_wrong(bs, hs, Fl.Frame{f, ws}, x), Nc.Beside.comes(k, bs, hs, b, Fl.Frame{f, ws}, x)>

def to.wrong(+bs: List<&2, Fl.Block>, +i: Fl.Step, +j: Fl.Step, e: {i == j : Fl.Step}, w: A.Ex(Nat, n => {Fl.State.run(n, bs, j) == Fl.Step.wrong{} : Fl.Step})) -> Reaches(bs, i, Fl.Step.wrong{}):
  %Equal.sym(Fl.Step, i, j, e) : Reaches(bs, _, Fl.Step.wrong{})
  reaches.of(bs, j, Fl.Step.wrong{}, w)

def to.start(+bs: List<&2, Fl.Block>, +i: Fl.Step, +j: Fl.Step, +z: Fl.Step, e: {i == j : Fl.Step}, w: A.Ex(Nat, n => {Fl.State.run(n, bs, j) == z : Fl.Step})) -> A.Ex(Nat, n => {Fl.State.run(n, bs, i) == z : Fl.Step}):
  %Equal.sym(Fl.Step, i, j, e) : A.Ex(Nat, n => {Fl.State.run(n, bs, _) == z : Fl.Step})
  w

def comes(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, +c: Fl.Code, +q: Free(b),
  en: @+fs: Ac.Fs() -> {Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}) == Wa.St(c, Fl.Val.con{x, ws}, fs) : Fl.Step}, +e0: {Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, Nil{}}) == Wa.St(c, Fl.Val.con{x, ws}, Nil{}) : Fl.Step},
  r: Wa.Reached(k, bs, hs, c, Fl.Val.con{x, ws}, Nil{}, b)) -> Nc.Beside.comes(k, bs, hs, b, Fl.Frame{f, ws}, x):
  (+z, (p, (+l, g))) = r
  (z, ((%Equal.sym(Fl.Step, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, Nil{}}), Wa.St(c, Fl.Val.con{x, ws}, Nil{}), e0) : {Nc.Beside.find(k, bs, _, hs) == Some{z} : Wa.MB()}; p),
    (is.like(b, z, l), +fs => needed(bs, b, z, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), fs, q, l,
      to.start(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), Wa.St(c, Fl.Val.con{x, ws}, fs), Wa.Start(z, fs), en(fs), g(fs))))))

def ends(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, +c: Fl.Code, +q: Free(b),
  en: @+fs: Ac.Fs() -> {Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}) == Wa.St(c, Fl.Val.con{x, ws}, fs) : Fl.Step}, +e0: {Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, Nil{}}) == Wa.St(c, Fl.Val.con{x, ws}, Nil{}) : Fl.Step},
  w: Wa.Walked(k, bs, hs, Nc.Holes.are_terms(hs, Fl.Val.con{x, ws}), c, Fl.Val.con{x, ws}, Nil{}, b)) -> Ends(k, bs, hs, b, f, ws, x):
  match w:
    case Inl{gone}:
      (g, r) = gone
      Inl{(g, +fs => to.wrong(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), Wa.St(c, Fl.Val.con{x, ws}, fs), en(fs), (k, r(fs))))}
    case Inr{r}:
      Inr{comes(k, bs, hs, b, f, ws, x, c, q, en, e0, r)}

def entered(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, found: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Wa.MB()}, +q: Free(b),
  +ws: Fl.Val, +x: Fl.Val, +s: A.Same(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}), e: Entry(Fl.Block.find(bs, f), Fl.Val.con{h, vs}, Fl.Val.con{x, ws})) ->
  Ends(k, bs, hs, b, f, ws, x):
  (+c, (ee, (un, en))) = e
  ends(k, bs, hs, b, f, ws, x, c, q, en, un, Re.walk(k, bs, Nc.Holes.are_terms(hs, Fl.Val.con{x, ws}), b, c, hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, Nil{}, Nil{}, s, Te.terms.start(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, s),
    (%ee : {Nc.Beside.find(k, bs, _, hs) == Some{b} : Wa.MB()}; found)))

def both(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, +found: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Wa.MB()}, +q: Free(b),
  +ws: Fl.Val, +x: Fl.Val, +s: A.Same(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws})) -> Ends(k, bs, hs, b, f, ws, x):
  entered(k, bs, hs, f, vs, h, b, found, q, ws, x, s,
    entry(Fl.Block.find(bs, f), k, bs, hs, b, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, A.same.length(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, s), found))

def needs(+bs: List<&2, Fl.Block>, +k: Nat, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, +found: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Wa.MB()}, +q: Free(b)) ->
  Nc.Beside.is_one(bs, b) & (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}) -> Ends(k, bs, hs, b, f, ws, x)):
  (is.one(bs, b, q), +ws => +x => s => both(k, bs, hs, f, vs, h, b, found, q, ws, x, A.same.of(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}, s)))

def found.needs(+bs: List<&2, Fl.Block>, +k: Nat, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +h: Fl.Val, +b: Nc.Beside, +found: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, h) == Some{b} : Wa.MB()}) ->
  Nc.Beside.is_one(bs, b) & (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike(hs, Fl.Val.con{h, vs}, Fl.Val.con{x, ws}) -> Ends(k, bs, hs, b, f, ws, x)):
  needs(bs, k, hs, f, vs, h, b, found, find.free(k, bs, Fl.Step.ret(bs, h, Con{Fl.Frame{f, vs}, Nil{}}), hs, b, found))

def Nc.a_fork_needs_both_calls(bs, k, hs, f, vs, h, b, found):
  found.needs(bs, k, hs, f, vs, h, b, found)
