# Drive: how the run of a block is put together, one instruction after the other
# ==============================================================================

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Naive/proofs/kit.bend as Nk
import ../../Code/proofs/fate.bend as Pf
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N

# Words
# -----

# no words are few
def ever.zero(+x: R.Cx) -> R.Ever(x, 0n):
  (0n, (True{}, (R.Cx.words(x), ({==}, {==}))))

def max.one.s(b: Bool, +v: Nat, +w: Nat, e: R.Data.if(b, {Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat})) -> N.Alt({Nat.max(1n+v, 1n+w) == 1n+v : Nat}, {Nat.max(1n+v, 1n+w) == 1n+w : Nat}):
  match b:
    case True{}:
      (True{}, Equal.cong(Nat, Nat, n => 1n+n, Nat.max(v, w), v, e))
    case False{}:
      (False{}, Equal.cong(Nat, Nat, n => 1n+n, Nat.max(v, w), w, e))

def max.one.of(+v: Nat, +w: Nat, h: N.Alt({Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat})) -> N.Alt({Nat.max(1n+v, 1n+w) == 1n+v : Nat}, {Nat.max(1n+v, 1n+w) == 1n+w : Nat}):
  (b, e) = h
  max.one.s(b, v, w, e)

# the larger number is one of the two
def max.one(v: Nat, w: Nat) -> N.Alt({Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat}):
  match v w:
    case 0n w0:
      (False{}, {==})
    case 1n+v0 0n:
      (True{}, {==})
    case 1n+(+v0) 1n+(+w0):
      max.one.of(v0, w0, max.one(v0, w0))

def ever.max.if(b: Bool, +x: R.Cx, +v: Nat, +w: Nat, hv: R.Ever(x, v), hw: R.Ever(x, w), e: R.Data.if(b, {Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat})) -> R.Ever(x, Nat.max(v, w)):
  match b:
    case True{}:
      %Equal.sym(Nat, Nat.max(v, w), v, e) : R.Ever(x, _)
      hv
    case False{}:
      %Equal.sym(Nat, Nat.max(v, w), w, e) : R.Ever(x, _)
      hw

def ever.max.of(+x: R.Cx, +v: Nat, +w: Nat, hv: R.Ever(x, v), hw: R.Ever(x, w), h: N.Alt({Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat})) -> R.Ever(x, Nat.max(v, w)):
  (b, e) = h
  ever.max.if(b, x, v, w, hv, hw, e)

def ever.max(+x: R.Cx, +v: Nat, +w: Nat, hv: R.Ever(x, v), hw: R.Ever(x, w)) -> R.Ever(x, Nat.max(v, w)):
  ever.max.of(x, v, w, hv, hw, max.one(v, w))

# Runs
# ----

# the block comes to its end
def end(-p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +e: Fl.State, h: N.End.right(e, x, n, q)) -> N.Runs(p, x, n, q, e):
  (0n, (e, ({==}, (ever.zero(x), h))))

# the program does the next instruction, in the state s
def step(+p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +s: Fl.State, +s2: Fl.State, +e: {Fl.State.step(Fs.Prog.blocks(p), s) == Fl.Step.next{s2} : Fl.Step},
  w: R.Ever(x, Fs.State.words(s)), h: N.Runs(p, x, n, q, s2)) -> N.Runs(p, x, n, q, s):
  (+j, +t, +r, v, g) = h
  +bs = Fs.Prog.blocks(p)
  +b = Equal.sym(Fl.Step, Fl.State.step(bs, s), Fl.Step.next{s2}, e)
  (1n+j, (t, ((%b : {Fl.State.run(j, bs, _) == Fl.Step.next{t} : Fl.Step}; r : {Fl.State.run(j, bs, Fl.State.step(bs, s)) == Fl.Step.next{t} : Fl.Step}),
    (ever.max(x, Fs.State.words(s), Fs.Run.words(j, bs, Fl.State.step(bs, s)), w, (%b : R.Ever(x, Fs.Run.words(j, bs, _)); v : R.Ever(x, Fs.Run.words(j, bs, Fl.State.step(bs, s))))), g))))

# Fewer words, more steps
# -----------------------

def lt.le(m: Nat, n: Nat, k: Nat, h: R.True(Nat.is_lt(m, n)), g: R.True(Nat.is_le(n, k))) -> R.True(Nat.is_lt(m, k)):
  match m n k:
    case +m0 0n _:
      K.lt.zero(R.True(Nat.is_lt(m0, k)), m0, h)
    case +m0 1n+_ 0n:
      K.ff(R.True(Nat.is_lt(m0, 0n)), g)
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+m0 1n+n0 1n+k0:
      lt.le(m0, n0, k0, h, g)

# at most as many words were held too
def held.le(-x: R.Cx, -n: Nat, +c: Nat, +v: Nat, +w: Nat, l: T.Le(v, w), h: R.Held(x, n, c, w)) -> R.Held(x, n, c, v):
  (first, (+u, (a, b))) = h
  (first, (u, (a, T.le.trans(v, w, Nat.add(c, u), l, b))))

def ever.le(-x: R.Cx, +v: Nat, +w: Nat, l: T.Le(v, w), h: R.Ever(x, w)) -> R.Ever(x, v):
  (n, g) = h
  (n, held.le(x, n, 8n, v, w, l, g))

# with some words more on both sides
def held.more(-x: R.Cx, -n: Nat, +c: Nat, +d: Nat, +w: Nat, l: T.Le(c, d), h: R.Held(x, n, c, w)) -> R.Held(x, n, d, w):
  (first, (+u, (a, b))) = h
  (first, (u, (a, T.le.trans(w, Nat.add(c, u), Nat.add(d, u), b, T.le.add(c, d, u, u, l, T.le.refl(u))))))

def held.ever(-x: R.Cx, +n: Nat, +c: Nat, +w: Nat, l: T.Le(c, 8n), h: R.Held(x, n, c, w)) -> R.Ever(x, w):
  (n, held.more(x, n, c, 8n, w, l, h))

# Several instructions
# --------------------

def next.of(s: Fl.Step, d: Fl.State) -> Fl.State:
  match s:
    case Fl.Step.next{t}:
      t
    case _:
      d

def next.inj(+s: Fl.State, +t: Fl.State, e: {Fl.Step.next{s} == Fl.Step.next{t} : Fl.Step}) -> {s == t : Fl.State}:
  Equal.cong(Fl.Step, Fl.State, r => next.of(r, s), Fl.Step.next{s}, Fl.Step.next{t}, e)

def max.l(+v: Nat, +w: Nat) -> T.Le(v, Nat.max(v, w)):
  match v w:
    case 0n +w0:
      T.le.zero(w0)
    case 1n+(+v0) 0n:
      T.le.refl(v0)
    case 1n+v0 1n+w0:
      max.l(v0, w0)

def max.r(+v: Nat, +w: Nat) -> T.Le(w, Nat.max(v, w)):
  match v w:
    case 0n +w0:
      T.le.refl(w0)
    case 1n+_ 0n:
      {==}
    case 1n+v0 1n+w0:
      max.r(v0, w0)

def is_next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

# a step that is an end stays so
def run.stays(j: Nat, -bs: List<&2, Fl.Block>, r: Fl.Step, +h: {is_next(r) == False{} : Bool}) -> {is_next(Fl.State.run(j, bs, r)) == False{} : Bool}:
  match j r:
    case _ Fl.Step.next{s}:
      K.ft({is_next(Fl.State.run(j, bs, Fl.Step.next{s})) == False{} : Bool}, h)
    case 0n Fl.Step.done{_}:
      {==}
    case 0n Fl.Step.stuck{}:
      {==}
    case 0n Fl.Step.wrong{}:
      {==}
    case 1n+_ Fl.Step.done{_}:
      {==}
    case 1n+_ Fl.Step.stuck{}:
      {==}
    case 1n+_ Fl.Step.wrong{}:
      {==}

def no.next(-G: Type, +j: Nat, +bs: List<&2, Fl.Block>, +r: Fl.Step, +h: {is_next(r) == False{} : Bool}, -s: Fl.State, +e: {Fl.State.run(j, bs, r) == Fl.Step.next{s} : Fl.Step}) -> G:
  K.ft(G, (%e : {is_next(_) == False{} : Bool}; run.stays(j, bs, r, h)))

# Frames
# ------

def eq.self(b: Bool) -> {Cd.Bool.is_eq(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def takes.top(fs: List<&2, Fl.Frame>, +E: D.Env, +g: Bool, h: R.True(N.Stack.takes(E, fs, g))) -> R.True(N.Stack.takes(E, fs, N.Stack.top(E, fs))):
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, _}, +rest}:
      K.and.i(Cd.Bool.is_eq(N.Fn.waits(E, f), N.Fn.waits(E, f)), N.Stack.takes(E, rest, N.Fn.gives(E, f)), eq.self(N.Fn.waits(E, f)), K.and.r(Cd.Bool.is_eq(N.Fn.waits(E, f), g), N.Stack.takes(E, rest, N.Fn.gives(E, f)), h))

# A call of K
# -----------

def On(-L: List<&2, Cd.Frame>, -fs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, List<&2, Cd.Frame>, top => {L == List.append(&2, Cd.Frame, top, fs) : List<&2, Cd.Frame>}>

def rest.on(b: Bool, xs: Cd.Val, -fs: List<&2, Cd.Frame>) -> On(Cd.Step.apply.rest(b, xs, fs), fs):
  match xs:
    case Cd.Val.con{+x, +y}:
      ([Cd.Frame{Cd.Code.apply{b, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, Cd.Val.con{Cd.Val.con{x, y}, Cd.Val.nil{}}}], {==})
    case Cd.Val.lab{_}:
      (Nil{}, {==})
    case Cd.Val.rfl{}:
      (Nil{}, {==})
    case Cd.Val.opq{}:
      (Nil{}, {==})
    case Cd.Val.tup{_, _, _}:
      (Nil{}, {==})
    case Cd.Val.fun{_, _, _}:
      (Nil{}, {==})
    case Cd.Val.exp{_, _}:
      (Nil{}, {==})
    case Cd.Val.pap{_, _, _}:
      (Nil{}, {==})
    case Cd.Val.nil{}:
      (Nil{}, {==})

def args.on(b: Bool, xs: Maybe<&2, Cd.Val>, -fs: List<&2, Cd.Frame>) -> On(Nk.After.rest(b, xs, fs), fs):
  match xs:
    case None{}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.con{_, +r}}}:
      rest.on(b, r, fs)
    case Some{Cd.Val.con{Cd.Val.con{_, _}, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.lab{_}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.lab{_}}}:
      (Nil{}, {==})
    case Some{Cd.Val.rfl{}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.rfl{}, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.rfl{}}}:
      (Nil{}, {==})
    case Some{Cd.Val.opq{}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.opq{}, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.opq{}}}:
      (Nil{}, {==})
    case Some{Cd.Val.tup{_, _, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.tup{_, _, _}, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.tup{_, _, _}}}:
      (Nil{}, {==})
    case Some{Cd.Val.fun{_, _, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.fun{_, _, _}, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.fun{_, _, _}}}:
      (Nil{}, {==})
    case Some{Cd.Val.exp{_, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.exp{_, _}, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.exp{_, _}}}:
      (Nil{}, {==})
    case Some{Cd.Val.pap{_, _, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.pap{_, _, _}, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.pap{_, _, _}}}:
      (Nil{}, {==})
    case Some{Cd.Val.nil{}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.nil{}, _}}:
      (Nil{}, {==})
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.nil{}}}:
      (Nil{}, {==})

def code.on(c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, -fs: List<&2, Cd.Frame>) -> On(Nk.State.after(kd, Cd.State{c, e, fs}), fs):
  match c:
    case Cd.Code.apply{+b, _, +p}:
      args.on(b, Cd.Atom.val(kd, e, p), fs)
    case Cd.Code.ret{_}:
      (Nil{}, {==})
    case Cd.Code.lit{_}:
      (Nil{}, {==})
    case Cd.Code.eval{_}:
      (Nil{}, {==})
    case Cd.Code.app{_, _, _}:
      (Nil{}, {==})
    case Cd.Code.call{_, _}:
      (Nil{}, {==})
    case Cd.Code.jump{_}:
      (Nil{}, {==})
    case Cd.Code.push{_, _, _}:
      (Nil{}, {==})
    case Cd.Code.tup{_, _, _, _}:
      (Nil{}, {==})
    case Cd.Code.con{_, _, _}:
      (Nil{}, {==})
    case Cd.Code.clo{_, _, _, _}:
      (Nil{}, {==})
    case Cd.Code.exp{_, _, _}:
      (Nil{}, {==})
    case Cd.Code.pap{_, _, _, _}:
      (Nil{}, {==})
    case Cd.Code.open{_, _}:
      (Nil{}, {==})
    case Cd.Code.split{_, _, _}:
      (Nil{}, {==})
    case Cd.Code.unpair{_, _}:
      (Nil{}, {==})
    case Cd.Code.data{_, _}:
      (Nil{}, {==})
    case Cd.Code.mat{_, _, _, _}:
      (Nil{}, {==})
    case Cd.Code.case{_, _, _, _, _}:
      (Nil{}, {==})
    case Cd.Code.rfl{_, _}:
      (Nil{}, {==})
    case Cd.Code.min{_, _}:
      (Nil{}, {==})
    case Cd.Code.cut{_, _}:
      (Nil{}, {==})
    case Cd.Code.more{_, _, _}:
      (Nil{}, {==})
    case Cd.Code.stuck{}:
      (Nil{}, {==})

def made.of(-x: R.Cx, +m: Nat, +t: Cd.State, -kf: List<&2, Cd.Frame>, at: {R.Cx.at(x, m) == Cd.Step.next{t} : Cd.Step}, h: On(Nk.State.after(R.Cx.defs(x), t), kf)) -> R.Made(x, kf):
  (+top, e) = h
  (m, (t, (top, (at, e))))

# K has the frames kf after m steps
def made.now(+x: R.Cx, +m: Nat, +c: Cd.Code, +e: Cd.Val, +kf: List<&2, Cd.Frame>, at: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{c, e, kf}} : Cd.Step}) -> R.Made(x, kf):
  made.of(x, m, Cd.State{c, e, kf}, kf, at, code.on(c, R.Cx.defs(x), e, kf))

def had.now(+x: R.Cx, -p: Cd.Step, +m: Nat, +c: Cd.Code, +e: Cd.Val, +kf: List<&2, Cd.Frame>, at: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{c, e, kf}} : Cd.Step}) -> R.Had(x, p, kf):
  (False{}, made.now(x, m, c, e, kf, at))

# frames above do not matter
def made.up(-x: R.Cx, +top: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>, h: R.Made(x, List.append(&2, Cd.Frame, top, kf))) -> R.Made(x, kf):
  (+m, (+t, (+top0, (at, e)))) = h
  (m, (t, (List.append(&2, Cd.Frame, top0, top), (at, (%Pf.app.app(top0, top, kf) : {Nk.State.after(R.Cx.defs(x), t) == _ : List<&2, Cd.Frame>}; e)))))

def stands.of(+x: R.Cx, +g: Bool, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, b: N.Below(R.Cx.env(x), g, fs, kf), h: R.Made(x, kf)) -> N.Stands(x, fs):
  (d, t) = b
  (kf, ((d, takes.top(fs, R.Cx.env(x), g, t)), h))

