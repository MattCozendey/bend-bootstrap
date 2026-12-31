# Drive: the walk of a run that is right
# ======================================
#
# live.bend says when the program is right at any state: K is beside it. FACT here.step: the next state is right too. FACT right.run: so are all that come, and
# none is wrong (never). FACT walk: the program is above a frame f, right. Then it comes to a right state that gives f a value, or K had the frame
# f too, with some frames above it.

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../../Targets/Spirv/tuning.bend as Tus
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../Native/impl.bend as Nt
import ../../Native/proofs/over_run.bend as Ov
import ../impl.bend as Dr
import ./den.bend as D
import ./live.bend as Lv
import ./rel.bend as R
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_long.bend as L
import ./run_pos.bend as Ps
import ./run_spec.bend as S
import ./run_steps.bend as M
import ./tab_kit.bend as K
import ../../../Shared/proofs/kit.bend as Kt

def Bs(+p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(p)


def State.frames(s: Fl.State) -> List<&2, Fl.Frame>:
  match s:
    case Fl.State{_, _, fs}:
      fs

def State.code(s: Fl.State) -> Fl.Code:
  match s:
    case Fl.State{c, _, _}:
      c

def next.state(r: Fl.Step, d: Fl.State) -> Fl.State:
  match r:
    case Fl.Step.next{s}:
      s
    case _:
      d

def next.inj(+s: Fl.State, +e: Fl.State, h: {Fl.Step.next{s} == Fl.Step.next{e} : Fl.Step}) -> {s == e : Fl.State}:
  Equal.cong(Fl.Step, Fl.State, r => next.state(r, s), Fl.Step.next{s}, Fl.Step.next{e}, h)

# One step
# --------

# a step that is an end comes to no state
def end.no(-G: Type, +j: Nat, +p: Fs.Prog, +r: Fl.Step, +e: Fl.State, +o: {Rk.is_next(r) == False{} : Bool}, h: {Fl.State.run(j, Bs(p), r) == Fl.Step.next{e} : Fl.Step}) -> G:
  K.ft(G, (%h : {Rk.is_next(_) == False{} : Bool}; (%Equal.sym(Fl.Step, Fl.State.run(j, Bs(p), r), r, M.run.end(j, Bs(p), r, o)) : {Rk.is_next(_) == False{} : Bool}; o)))

# the block comes to its end in j steps from r
def runs.here(r: Fl.Step, +j: Nat, +p: Fs.Prog, -x: R.Cx, +n: Nat, +q: Nat, +e: Fl.State, h: {Fl.State.run(j, Bs(p), r) == Fl.Step.next{e} : Fl.Step}, w: R.Ever(x, Fs.Run.words(j, Bs(p), r)), i: R.True(N.Inner(j, Bs(p), r)), g: N.End.right(e, x, n, q)) -> Lv.Here(r, p, x):
  match r:
    case Fl.Step.next{+t}:
      (n, (q, (True{}, (j, (e, (h, ((w, i), g)))))))
    case Fl.Step.done{+v}:
      end.no(Lv.Here(Fl.Step.done{v}, p, x), j, p, Fl.Step.done{v}, e, {==}, h)
    case Fl.Step.stuck{}:
      end.no(Lv.Here(Fl.Step.stuck{}, p, x), j, p, Fl.Step.stuck{}, e, {==}, h)
    case Fl.Step.wrong{}:
      end.no(Lv.Here(Fl.Step.wrong{}, p, x), j, p, Fl.Step.wrong{}, e, {==}, h)

def block.runs(-p: Fs.Prog, +x: R.Cx, -f: Nt.Fn, -t: Dr.Tpl, -c: Fl.Code, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, does: N.Block.right(p, R.Cx.env(x), f, t, c), +beg: N.Begins(f, t, x, n, env, fs, kf), +real: N.Real(x)) -> N.Runs(p, x, n, N.Rank.of(f, t), Fl.State{c, env, fs}):
  does(x)(n)(env)(fs)(kf)({==})(beg)(real)

# from the start of a block the program comes to its end
def starts.runs(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +s: Fl.State, +n: Nat, +q: Nat, h: S.Starts.at(s, p, x, n, q)) -> N.Runs(p, x, n, q, s):
  (+f, (+t, (+c, (+env, (+fs, (+kf, (+es, (eb, (eq, beg0))))))))) = h
  +beg = {beg0 : N.Begins(f, t, x, n, env, fs, kf)}
  %Equal.sym(Nat, q, N.Rank.of(f, t), eq) : N.Runs(p, x, n, _, s)
  %Equal.sym(Fl.State, s, Fl.State{c, env, fs}, es) : N.Runs(p, x, n, N.Rank.of(f, t), _)
  block.runs(p, x, f, t, c, n, env, fs, kf, L.whole.blocks(~limits, p, R.Cx.env(x), w)(f)(t)(c)(eb)(L.begins.spec(f, t, x, n, env, fs, kf, beg)), beg, real)

def side.here(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +s: Fl.State, +n: Nat, +q: Nat, h: R.Data.if(b, S.Starts.at(s, p, x, n, q), S.Evals.at(s, x, n))) -> Lv.State.here(s, p, x):
  match b:
    case True{}:
      (n, (q, (True{}, starts.runs(~limits, p, x, w, real, s, n, q, h))))
    case False{}:
      (n, (q, (False{}, h)))

# a step that is right after a block has K beside it
def right.here(~limits: Cfg.Limits, r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +n: Nat, +q: Nat, h: S.Step.right(r, p, x, n, q)) -> Lv.Here(r, p, x):
  match r:
    case Fl.Step.next{+t}:
      (+m, (+k, (_, (b, g)))) = h
      side.here(~limits, b, p, x, w, real, t, m, k, g)
    case Fl.Step.done{_}:
      h
    case Fl.Step.stuck{}:
      h
    case Fl.Step.wrong{}:
      h

def runs.step(~limits: Cfg.Limits, j: Nat, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +n: Nat, +q: Nat, +e: Fl.State,
  h: {Fl.State.run(j, Bs(p), Fl.Step.next{s}) == Fl.Step.next{e} : Fl.Step}, v: R.Ever(x, Fs.Run.words(j, Bs(p), Fl.Step.next{s})), iv: R.True(N.Inner(j, Bs(p), Fl.Step.next{s})), g: N.End.right(e, x, n, q)) -> Lv.Here(Fl.State.step(Bs(p), s), p, x):
  match j:
    case 0n:
      right.here(~limits, Fl.State.step(Bs(p), s), p, x, w, real, n, q,
        S.end.step(p, x, L.whole.has(~limits, p, R.Cx.env(x), w), real, s, i, n, q, (%Equal.sym(Fl.State, s, e, next.inj(s, e, h)) : N.End.right(_, x, n, q); g)))
    case 1n+(+k):
      runs.here(Fl.State.step(Bs(p), s), k, p, x, n, q, e, h,
        Rk.ever.le(x, Fs.Run.words(k, Bs(p), Fl.State.step(Bs(p), s)), Nat.max(Fs.State.words(s), Fs.Run.words(k, Bs(p), Fl.State.step(Bs(p), s))), Rk.max.r(Fs.State.words(s), Fs.Run.words(k, Bs(p), Fl.State.step(Bs(p), s))), v), K.and.r(N.State.stays(s), N.Inner(k, Bs(p), Fl.State.step(Bs(p), s)), iv), g)

def alt.step(~limits: Cfg.Limits, b: Bool, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +n: Nat, +q: Nat, h: R.Data.if(b, N.Runs(p, x, n, q, s), S.Evals.at(s, x, n))) ->
  Lv.Here(Fl.State.step(Bs(p), s), p, x):
  match b:
    case True{}:
      (+j, (+e, (a, ((v, k), g)))) = h
      runs.step(~limits, j, s, p, x, w, real, i, n, q, e, a, v, k, g)
    case False{}:
      right.here(~limits, Fl.State.step(Bs(p), s), p, x, w, real, n, 0n, S.eval.step(p, x, L.whole.has(~limits, p, R.Cx.env(x), w), real, s, i, n, h))

# FACT W1: the next step is right
def here.step(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), h: Lv.Here(Fl.Step.next{s}, p, x)) -> Lv.Here(Fl.State.step(Bs(p), s), p, x):
  (+n, (+q, (b, g))) = h
  alt.step(~limits, b, s, p, x, w, real, i, n, q, g)

# Any number of steps
# -------------------

def here.run(~limits: Cfg.Limits, n: Nat, r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: L.In(r, R.Cx.env(x), p), h: Lv.Here(r, p, x)) -> Lv.Here(Fl.State.run(n, Bs(p), r), p, x):
  match n r:
    case 0n _:
      h
    case 1n+(+m) Fl.Step.next{+s}:
      here.run(~limits, m, Fl.State.step(Bs(p), s), p, x, w, real, L.in.step(~limits, p, R.Cx.env(x), w, s, i), here.step(~limits, s, p, x, w, real, i, h))
    case 1n+_ Fl.Step.done{_}:
      h
    case 1n+_ Fl.Step.stuck{}:
      h
    case 1n+_ Fl.Step.wrong{}:
      h

# FACT W2: a run from a right step stays right
def right.run(~limits: Cfg.Limits, +n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, h: Lv.Right(~limits, r, p, x)) -> Lv.Right(~limits, Fl.State.run(n, Bs(p), r), p, x):
  (+w, (+real, (+i, g))) = h
  (w, (real, (L.in.run(~limits, n, r, p, R.Cx.env(x), w, i), here.run(~limits, n, r, p, x, w, real, i, g))))

# FACT W2: a right step is not wrong
def never(~limits: Cfg.Limits, -p: Fs.Prog, -x: R.Cx, h: Lv.Right(~limits, Fl.Step.wrong{}, p, x)) -> Empty:
  (_, (_, (_, g))) = h
  g

# A frame below
# -------------

def Frs() -> Data:
  List<&2, Fl.Frame>

def On(+top: Frs(), +f: Fl.Frame, +fs: Frs()) -> Frs():
  List.append(&2, Fl.Frame, top, Con{f, fs})

# the state t has the frames fs, and its instruction is one that can end with a value: it gives v to fs
def Last(-t: Fl.State, -p: Fs.Prog, -v: Fl.Val, -fs: Frs()) -> Data:
  R.P3({State.frames(t) == fs : Frs()}, {Ov.Is.end(State.code(t)) == True{} : Bool}, {Fl.State.step(Fs.Prog.blocks(p), t) == Fl.Step.ret(Fs.Prog.blocks(p), v, fs) : Fl.Step})

# from the step r on, the frame f gets a value
def Gives(-r: Fl.Step, -p: Fs.Prog, -f: Fl.Frame, -fs: Frs()) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Fl.State, t => Sigma<&2, &2, Fl.Val, v => R.P2({Fl.State.run(k, Fs.Prog.blocks(p), r) == Fl.Step.next{t} : Fl.Step}, Last(t, p, v, Con{f, fs}))>>>

# the same, and the state t is right
def Comes(-r: Fl.Step, -p: Fs.Prog, -x: R.Cx, -f: Fl.Frame, -fs: Frs()) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Fl.State, t => Sigma<&2, &2, Fl.Val, v => R.P3({Fl.State.run(k, Fs.Prog.blocks(p), r) == Fl.Step.next{t} : Fl.Step}, Lv.Here(Fl.Step.next{t}, p, x), Last(t, p, v, Con{f, fs}))>>>

# K had the frame f, with some frames above it
def Kept(-x: R.Cx, -f: Fl.Frame, -fs: Frs()) -> Data:
  Sigma<&2, &2, Frs(), top => N.Stands(x, List.append(&2, Fl.Frame, top, Con{f, fs}))>

def Walked(-r: Fl.Step, -p: Fs.Prog, -x: R.Cx, -f: Fl.Frame, -fs: Frs()) -> Data:
  N.Alt(Gives(r, p, f, fs), Kept(x, f, fs))

def Went(-r: Fl.Step, -p: Fs.Prog, -x: R.Cx, -f: Fl.Frame, -fs: Frs()) -> Data:
  N.Alt(Comes(r, p, x, f, fs), Kept(x, f, fs))

def walked.up(b: Bool, -s: Fl.State, -p: Fs.Prog, -x: R.Cx, -f: Fl.Frame, -fs: Frs(), h: R.Data.if(b, Gives(Fl.State.step(Fs.Prog.blocks(p), s), p, f, fs), Kept(x, f, fs))) -> Walked(Fl.Step.next{s}, p, x, f, fs):
  match b:
    case True{}:
      (+k, g) = h
      (True{}, (1n+k, g))
    case False{}:
      (False{}, h)

# Where K had the frames
# ----------------------

def fine(~limits: Cfg.Limits, +x: R.Cx, +real: N.Real(x), +n: Nat) -> R.Fine(x, n):
  L.sane.fine(x, n, S.run.sane(x, real, n))

# at the start of a block
def place.made(~limits: Cfg.Limits, +l: D.Fit, +t: Dr.Tpl, +x: R.Cx, +real: N.Real(x), +n: Nat, +env: Fl.Val, +kf: List<&2, Cd.Frame>, h: N.Place(l, t, x, n, env, kf)) -> R.Made(x, kf):
  (a, _) = h
  Ps.pos.made(l, t, x, n, env, kf, a, fine(~limits, x, real, n))

def starts.stands(~limits: Cfg.Limits, +c: Fl.Code, +env: Fl.Val, +fs: Frs(), +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +n: Nat, -q: Nat, h: S.Starts.at(Fl.State{c, env, fs}, p, x, n, q)) -> N.Stands(x, fs):
  (+f, (+t, (+c2, (+env2, (+fs2, (+kf, (e, (_, (_, (_, (bl, (pl, _))))))))))))  = h
  +e2 = {Equal.cong(Fl.State, Frs(), z => State.frames(z), Fl.State{c, env, fs}, Fl.State{c2, env2, fs2}, e) : {fs == fs2 : Frs()}}
  %Equal.sym(Frs(), fs, fs2, e2) : N.Stands(x, _)
  Rk.stands.of(x, N.Fn.gives(R.Cx.env(x), f), fs2, kf, bl, place.made(~limits, D.Fn.gets(R.Cx.env(x), f), t, x, real, n, env2, kf, pl))

def evals.stands(+c: Fl.Code, +env: Fl.Val, +fs: Frs(), +x: R.Cx, +n: Nat, h: S.Evals.at(Fl.State{c, env, fs}, x, n)) -> N.Stands(x, fs):
  (+v, (+u, (+fs2, (+kf, (e, (_, (_, (bl, at)))))))) = h
  +e2 = {Equal.cong(Fl.State, Frs(), z => State.frames(z), Fl.State{c, env, fs}, Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs2}, e) : {fs == fs2 : Frs()}}
  %Equal.sym(Frs(), fs, fs2, e2) : N.Stands(x, _)
  Rk.stands.of(x, False{}, fs2, kf, bl, Rk.made.now(x, n, Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{u, Cd.Val.nil{}}, kf, at))

def side.stands(~limits: Cfg.Limits, b: Bool, +c: Fl.Code, +env: Fl.Val, +fs: Frs(), +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +n: Nat, -q: Nat, h: R.Data.if(b, S.Starts.at(Fl.State{c, env, fs}, p, x, n, q), S.Evals.at(Fl.State{c, env, fs}, x, n))) -> N.Stands(x, fs):
  match b:
    case True{}:
      starts.stands(~limits, c, env, fs, p, x, real, n, q, h)
    case False{}:
      evals.stands(c, env, fs, x, n, h)

# where a block ends with a call that is stuck
# --------------------------------------------

# a call of K is a state on the frames kf, or it is stuck or wrong
def Calls(s: Cd.Step, -kf: List<&2, Cd.Frame>) -> Data:
  match s:
    case Cd.Step.next{Cd.State{_, _, +gs}}:
      Rk.On(gs, kf)
    case Cd.Step.done{_}:
      Empty
    case Cd.Step.stuck{}:
      Unit
    case Cd.Step.wrong{}:
      Unit

def calls.if(ok: Bool, -c: Cd.Code, -e: Cd.Val, -kf: List<&2, Cd.Frame>) -> Calls(Cd.Step.if(ok, Cd.State{c, e, kf}), kf):
  match ok:
    case True{}:
      (Nil{}, {==})
    case False{}:
      Unit{}

def calls.call(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Calls(Cd.Step.call(d, vs, kf), kf):
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      (Nil{}, {==})
    case Some{Cd.Def.run{_, _}}:
      Unit{}
    case None{}:
      Unit{}

def calls.pap(ok: Bool, +ds: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, -vs: Cd.Val, -d: Bool, -y: Cd.Val, -kf: List<&2, Cd.Frame>) -> Calls(Cd.Step.app.pap(ok, ds, k, vs, d, y, kf), kf):
  match ok:
    case True{}:
      calls.call(Cd.Def.find(ds, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{y, Cd.Val.nil{}}}), kf)
    case False{}:
      Unit{}

def calls.app(+ds: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, -y: Cd.Val, -kf: List<&2, Cd.Frame>) -> Calls(Cd.Step.app(ds, d, f, y, kf), kf):
  match f:
    case Cd.Val.fun{+d2, +g, +vs}:
      calls.if(Cd.Bool.is_eq(d, d2), g, Cd.Val.snoc(vs, y), kf)
    case Cd.Val.pap{+k, +d2, +vs}:
      calls.pap(Cd.Bool.is_eq(d, d2), ds, k, vs, d, y, kf)
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def calls.nx(s: Cd.Step, -kf: List<&2, Cd.Frame>, n: {R.Step.is_stuck(s) == False{} : Bool}, h: Calls(s, kf)) -> Ps.Nx.step(s, kf):
  match s:
    case Cd.Step.next{Cd.State{_, _, _}}:
      h
    case Cd.Step.done{+v}:
      Empty.absurd(Ps.Nx.step(Cd.Step.done{v}, kf), h)
    case Cd.Step.stuck{}:
      K.ft({False{} == True{} : Bool}, n)
    case Cd.Step.wrong{}:
      Unit{}

def had.made(~limits: Cfg.Limits, b: Bool, +x: R.Cx, +real: N.Real(x), +m: Nat, +d: Bool, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, at: {R.Cx.at(x, m) == Cd.Step.app(R.Cx.defs(x), d, u, v, kf) : Cd.Step},
  h: R.Data.if(b, {R.Step.is_stuck(Cd.Step.app(R.Cx.defs(x), d, u, v, kf)) == False{} : Bool}, R.Made(x, kf))) -> R.Made(x, kf):
  match b:
    case True{}:
      Ps.step.made(R.Cx.at(x, m), x, m, kf, {==}, (%Equal.sym(Cd.Step, R.Cx.at(x, m), Cd.Step.app(R.Cx.defs(x), d, u, v, kf), at) : Ps.Nx.step(_, kf); calls.nx(Cd.Step.app(R.Cx.defs(x), d, u, v, kf), kf, h, calls.app(R.Cx.defs(x), d, u, v, kf))), fine(~limits, x, real, m))
    case False{}:
      h

def app.made(~limits: Cfg.Limits, +x: R.Cx, +real: N.Real(x), -n: Nat, +d: Bool, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -w: Nat, gt: N.Gets(x, n, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), 0n, w), h: R.Had(x, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), kf)) -> R.Made(x, kf):
  (+m, (_, (at, _))) = gt
  (b, had) = h
  had.made(~limits, b, x, real, m, d, u, v, kf, at, had)

# Ends that are not stuck
# -----------------------

def is_stuck(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

def Goes(-s: Fl.Step) -> Data:
  {is_stuck(s) == False{} : Bool}

def start.goes(ok: Bool, -c: Fl.Code, -vs: Fl.Val, -fs: Frs()) -> Goes(Fl.Step.start(ok, c, vs, fs)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def enter.goes(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, -fs: Frs()) -> Goes(Fl.Step.enter(b, w, vs, fs)):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start.goes(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs)
    case None{}:
      {==}

def ret.goes(+bs: List<&2, Fl.Block>, +v: Fl.Val, fs: Frs()) -> Goes(Fl.Step.ret(bs, v, fs)):
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter.goes(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest)

def pair.goes(b: Bool, -q: Bk.Quan, -a: Fl.Val, -c: Fl.Val, -fs: Frs()) -> Goes(Fl.Step.eval.pair(b, q, a, c, fs)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def two.goes(t: Maybe<&2, Fl.Two>, +bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: Frs()) -> Goes(Fl.Step.eval.two(bs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair.goes(Cd.Quan.is_dead(q), q, a, b, fs)
    case None{}:
      ret.goes(bs, v, fs)

# v: a value that runs is no data (b)
def eval.goes(b: Bool, +bs: List<&2, Fl.Block>, v: Fl.Val, +fs: Frs()) -> Goes(Fl.Step.eval.if(b, bs, v, fs)):
  match b v:
    case True{} +v0:
      ret.goes(bs, v0, fs)
    case False{} Fl.Val.exp{+f, +vs}:
      enter.goes(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs)
    case False{} Fl.Val.lab{+x0}:
      two.goes(Fl.Val.two(Fl.Val.lab{x0}), bs, Fl.Val.lab{x0}, fs)
    case False{} Fl.Val.rfl{}:
      two.goes(Fl.Val.two(Fl.Val.rfl{}), bs, Fl.Val.rfl{}, fs)
    case False{} Fl.Val.opq{}:
      two.goes(Fl.Val.two(Fl.Val.opq{}), bs, Fl.Val.opq{}, fs)
    case False{} Fl.Val.tup{+x0, +x1, +x2}:
      two.goes(Fl.Val.two(Fl.Val.tup{x0, x1, x2}), bs, Fl.Val.tup{x0, x1, x2}, fs)
    case False{} Fl.Val.ctor{+x0, +x1}:
      two.goes(Fl.Val.two(Fl.Val.ctor{x0, x1}), bs, Fl.Val.ctor{x0, x1}, fs)
    case False{} Fl.Val.nat{+x0}:
      two.goes(Fl.Val.two(Fl.Val.nat{x0}), bs, Fl.Val.nat{x0}, fs)
    case False{} Fl.Val.u32{+x0}:
      two.goes(Fl.Val.two(Fl.Val.u32{x0}), bs, Fl.Val.u32{x0}, fs)
    case False{} Fl.Val.word{+x0, +x1}:
      two.goes(Fl.Val.two(Fl.Val.word{x0, x1}), bs, Fl.Val.word{x0, x1}, fs)
    case False{} Fl.Val.odd{+x0}:
      two.goes(Fl.Val.two(Fl.Val.odd{x0}), bs, Fl.Val.odd{x0}, fs)
    case False{} Fl.Val.fun{+x0, +x1}:
      two.goes(Fl.Val.two(Fl.Val.fun{x0, x1}), bs, Fl.Val.fun{x0, x1}, fs)
    case False{} Fl.Val.nil{}:
      two.goes(Fl.Val.two(Fl.Val.nil{}), bs, Fl.Val.nil{}, fs)
    case False{} Fl.Val.con{+x0, +x1}:
      two.goes(Fl.Val.two(Fl.Val.con{x0, x1}), bs, Fl.Val.con{x0, x1}, fs)

def with.goes(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Step, h: @+v: Fl.Val -> Goes(f(v))) -> Goes(Fl.Step.with(m, f)):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      {==}

def gate.goes(b: Bool, +bs: List<&2, Fl.Block>, +s: Fl.State, h: Goes(Fl.State.step.of(bs, s))) -> Goes(Fl.State.step.if(b, bs, s)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def not.stuck(-G: Type, -s: Fl.Step, h: Goes(s), q: {s == Fl.Step.stuck{} : Fl.Step}) -> G:
  K.ft(G, (%q : {is_stuck(_) == False{} : Bool}; h))

# LEMMA: where the program is stuck at the end of a block, K had the frames
def end.stands(~limits: Cfg.Limits, c: Fl.Code, +env: Fl.Val, +fs: Frs(), +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), -n: Nat, -q: Nat, g: N.End.right(Fl.State{c, env, fs}, x, n, q), z: {Fl.State.step(Bs(p), Fl.State{c, env, fs}) == Fl.Step.stuck{} : Fl.Step}) -> N.Stands(x, fs):
  match c:
    case Fl.Code.ret{+a}:
      not.stuck(N.Stands(x, fs), Fl.State.step(Bs(p), Fl.State{Fl.Code.ret{a}, env, fs}), gate.goes(Fl.State.is_fine(Fl.State{Fl.Code.ret{a}, env, fs}), Bs(p), Fl.State{Fl.Code.ret{a}, env, fs}, with.goes(Fl.Atom.val(env, a), v => Fl.Step.ret(Bs(p), v, fs), +v => ret.goes(Bs(p), v, fs))), z)
    case Fl.Code.eval{+a}:
      not.stuck(N.Stands(x, fs), Fl.State.step(Bs(p), Fl.State{Fl.Code.eval{a}, env, fs}), gate.goes(Fl.State.is_fine(Fl.State{Fl.Code.eval{a}, env, fs}), Bs(p), Fl.State{Fl.Code.eval{a}, env, fs}, with.goes(Fl.Atom.val(env, a), v => Fl.Step.eval(Bs(p), v, fs), +v => eval.goes(Fl.Val.is_data(v), Bs(p), v, fs))), z)
    case Fl.Code.jump{+f, +as}:
      not.stuck(N.Stands(x, fs), Fl.State.step(Bs(p), Fl.State{Fl.Code.jump{f, as}, env, fs}), gate.goes(Fl.State.is_fine(Fl.State{Fl.Code.jump{f, as}, env, fs}), Bs(p), Fl.State{Fl.Code.jump{f, as}, env, fs}, with.goes(Fl.Atom.vals(env, as), vs => Fl.Step.enter(Fl.Block.find(Bs(p), f), Fl.Way.run{}, vs, fs), +vs => enter.goes(Fl.Block.find(Bs(p), f), Fl.Way.run{}, vs, fs))), z)
    case Fl.Code.app{+d, +f, +a}:
      (+u, (+v, (+kf, (_, (_, (+bl, (gt, had))))))) = g
      Rk.stands.of(x, False{}, fs, kf, bl, app.made(~limits, x, real, n, d, u, v, kf, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), gt, had))
    case Fl.Code.apply{+t, +f, +a}:
      (+u, (+v, (+kf, (_, (_, (_, (+bl, (_, had)))))))) = g
      Rk.stands.of(x, False{}, fs, kf, bl, had)
    case Fl.Code.min{+a, +b}:
      (+u, (+v, (+kf, (_, (_, (+bl, (_, had))))))) = g
      Rk.stands.of(x, False{}, fs, kf, bl, had)
    case Fl.Code.op{_, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.open{_, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.split{_, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.unpair{_, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.pair{_, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.data{_, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.rfl{_, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.mat{_, _, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.norm{_, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.arm{_, _, _, _, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.more{_, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.num{_, _, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.test{_, _, _, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.len{_, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.at{_, _, _, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.put{_, _, _, _, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.push{_, _, _}:
      (_, (_, h)) = g
      h
    case Fl.Code.stuck{}:
      (_, (_, h)) = g
      h

def state.stands(~limits: Cfg.Limits, e: Fl.State, +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), -n: Nat, -q: Nat, g: N.End.right(e, x, n, q), z: {Fl.State.step(Bs(p), e) == Fl.Step.stuck{} : Fl.Step}) -> N.Stands(x, State.frames(e)):
  match e:
    case Fl.State{+c, +env, +fs}:
      end.stands(~limits, c, env, fs, p, x, real, n, q, g, z)


# The walk
# --------

def nil.on(top: Frs(), -f: Fl.Frame, -fs: Frs(), z: {Ov.is_nil(top) == True{} : Bool}) -> {On(top, f, fs) == Con{f, fs} : Frs()}:
  match top:
    case Nil{}:
      {==}
    case Con{+g, +more}:
      K.ff({On(Con{g, more}, f, fs) == Con{f, fs} : Frs()}, z)

# the state e above the frame f gives it the value v
def last.gives(+e: Fl.State, +p: Fs.Prog, +f: Fl.Frame, +fs: Frs(), +top: Frs(), +v: Fl.Val, k: {State.frames(e) == On(top, f, fs) : Frs()}, +z: {Ov.Quits(State.code(e), top) == True{} : Bool}, i: {Fl.State.step(Bs(p), e) == Fl.Step.ret(Bs(p), v, Con{f, fs}) : Fl.Step}) ->
  Gives(Fl.Step.next{e}, p, f, fs):
  (0n, (e, (v, ({==}, (Equal.trans(Frs(), State.frames(e), On(top, f, fs), Con{f, fs}, k, nil.on(top, f, fs, K.and.r(Ov.Is.end(State.code(e)), Ov.is_nil(top), z))), (K.and.l(Ov.Is.end(State.code(e)), Ov.is_nil(top), z), i))))))

# the program is above the frame f at the end e of a block. The next step
def next.walked(~limits: Cfg.Limits, r: Fl.Step, +e: Fl.State, +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +n: Nat, +q: Nat, +f: Fl.Frame, +fs: Frs(), +top: Frs(), +z: {Fl.State.step(Bs(p), e) == r : Fl.Step}, k: {State.frames(e) == On(top, f, fs) : Frs()}, g: N.End.right(e, x, n, q),
  o: S.Step.right(r, p, x, n, q), a: Ov.Above(r, Con{f, fs})) -> Kept(x, f, fs):
  match r:
    case Fl.Step.next{Fl.State{+c, +env, +js}}:
      (+m, (+k2, (_, (b, h)))) = o
      (+top2, +i) = a
      (top2, (%i : N.Stands(x, _); side.stands(~limits, b, c, env, js, p, x, real, m, k2, h)))
    case Fl.Step.done{_}:
      Empty.absurd(Kept(x, f, fs), a)
    case Fl.Step.wrong{}:
      Empty.absurd(Kept(x, f, fs), o)
    case Fl.Step.stuck{}:
      (top, (%k : N.Stands(x, _); state.stands(~limits, e, p, x, real, n, q, g, z)))

def end.walked(~limits: Cfg.Limits, b: Bool, +e: Fl.State, +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +n: Nat, +q: Nat, +f: Fl.Frame, +fs: Frs(), +top: Frs(), k: {State.frames(e) == On(top, f, fs) : Frs()}, g: N.End.right(e, x, n, q), o: S.Step.right(Fl.State.step(Bs(p), e), p, x, n, q),
  a: Ov.If(b, Kt.P2({Ov.Quits(State.code(e), top) == True{} : Bool}, Ov.Gets(Bs(p), Fl.State.step(Bs(p), e), Con{f, fs})), Ov.Above(Fl.State.step(Bs(p), e), Con{f, fs}))) -> Walked(Fl.Step.next{e}, p, x, f, fs):
  match b:
    case True{}:
      (z, (+v, i)) = a
      (True{}, last.gives(e, p, f, fs, top, v, k, z, i))
    case False{}:
      (False{}, next.walked(~limits, Fl.State.step(Bs(p), e), e, p, x, real, n, q, f, fs, top, {==}, k, g, o, a))

def frames.split(e: Fl.State, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +fs: Frs(), +top: Frs(), k: {State.frames(e) == On(top, f, fs) : Frs()}) -> Ov.Splits(bs, Ov.Quits(State.code(e), top), Fl.State.step(bs, e), Con{f, fs}):
  match e:
    case Fl.State{+c, +env, +js}:
      %Equal.sym(Frs(), js, On(top, f, fs), k) : Ov.Splits(bs, Ov.Quits(c, top), Fl.State.step(bs, Fl.State{c, env, _}), Con{f, fs})
      Ov.split(c, bs, env, top, f, fs)

def end.split(~limits: Cfg.Limits, +e: Fl.State, +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +n: Nat, +q: Nat, +f: Fl.Frame, +fs: Frs(), +top: Frs(), k: {State.frames(e) == On(top, f, fs) : Frs()}, g: N.End.right(e, x, n, q), o: S.Step.right(Fl.State.step(Bs(p), e), p, x, n, q),
  a: Ov.Splits(Bs(p), Ov.Quits(State.code(e), top), Fl.State.step(Bs(p), e), Con{f, fs})) -> Walked(Fl.Step.next{e}, p, x, f, fs):
  (+b, h) = a
  end.walked(~limits, b, e, p, x, real, n, q, f, fs, top, k, g, o, h)

# the claim for j more steps
def Later(~limits: Cfg.Limits, +j: Nat, +e: Fl.State, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Frs()) -> Type:
  @+t: Fl.State -> @+top: Frs() -> @i: S.Within(t, S.Env.names(R.Cx.env(x)), p) -> @k: {State.frames(t) == On(top, f, fs) : Frs()} -> @h: {Fl.State.run(j, Bs(p), Fl.Step.next{t}) == Fl.Step.next{e} : Fl.Step} -> Walked(Fl.Step.next{t}, p, x, f, fs)

def above.walked(~limits: Cfg.Limits, r: Fl.Step, +j: Nat, +e: Fl.State, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Frs(), i: L.In(r, R.Cx.env(x), p), a: Ov.Above(r, Con{f, fs}), h: {Fl.State.run(j, Bs(p), r) == Fl.Step.next{e} : Fl.Step}, ih: Later(~limits, j, e, p, x, f, fs)) ->
  Walked(r, p, x, f, fs):
  match r:
    case Fl.Step.next{Fl.State{+c, +env, +js}}:
      (+top2, k) = a
      ih(Fl.State{c, env, js})(top2)(i)(k)(h)
    case Fl.Step.done{+v}:
      end.no(Walked(Fl.Step.done{v}, p, x, f, fs), j, p, Fl.Step.done{v}, e, {==}, h)
    case Fl.Step.stuck{}:
      end.no(Walked(Fl.Step.stuck{}, p, x, f, fs), j, p, Fl.Step.stuck{}, e, {==}, h)
    case Fl.Step.wrong{}:
      end.no(Walked(Fl.Step.wrong{}, p, x, f, fs), j, p, Fl.Step.wrong{}, e, {==}, h)

def up(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -f: Fl.Frame, -fs: Frs(), h: Walked(Fl.State.step(Fs.Prog.blocks(p), s), p, x, f, fs)) -> Walked(Fl.Step.next{s}, p, x, f, fs):
  (b, g) = h
  walked.up(b, s, p, x, f, fs, g)

def step.walked(~limits: Cfg.Limits, b: Bool, +j: Nat, +s: Fl.State, +e: Fl.State, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Frs(), +top: Frs(), k: {State.frames(s) == On(top, f, fs) : Frs()}, i: L.In(Fl.State.step(Bs(p), s), R.Cx.env(x), p),
  a: Ov.If(b, Kt.P2({Ov.Quits(State.code(s), top) == True{} : Bool}, Ov.Gets(Bs(p), Fl.State.step(Bs(p), s), Con{f, fs})), Ov.Above(Fl.State.step(Bs(p), s), Con{f, fs})), h: {Fl.State.run(j, Bs(p), Fl.State.step(Bs(p), s)) == Fl.Step.next{e} : Fl.Step}, ih: Later(~limits, j, e, p, x, f, fs)) -> Walked(Fl.Step.next{s}, p, x, f, fs):
  match b:
    case True{}:
      (z, (+v, g)) = a
      (True{}, last.gives(s, p, f, fs, top, v, k, z, g))
    case False{}:
      up(s, p, x, f, fs, above.walked(~limits, Fl.State.step(Bs(p), s), j, e, p, x, f, fs, i, a, h, ih))

def step.split(~limits: Cfg.Limits, +j: Nat, +s: Fl.State, +e: Fl.State, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Frs(), +top: Frs(), k: {State.frames(s) == On(top, f, fs) : Frs()}, i: L.In(Fl.State.step(Bs(p), s), R.Cx.env(x), p), a: Ov.Splits(Bs(p), Ov.Quits(State.code(s), top), Fl.State.step(Bs(p), s), Con{f, fs}),
  h: {Fl.State.run(j, Bs(p), Fl.State.step(Bs(p), s)) == Fl.Step.next{e} : Fl.Step}, ih: Later(~limits, j, e, p, x, f, fs)) -> Walked(Fl.Step.next{s}, p, x, f, fs):
  (+b, g) = a
  step.walked(~limits, b, j, s, e, p, x, f, fs, top, k, i, g, h, ih)

# to the end e of the block, and one step more
def runs.walked(~limits: Cfg.Limits, j: Nat, +s: Fl.State, +e: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +n: Nat, +q: Nat, +f: Fl.Frame, +fs: Frs(), +top: Frs(), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p),
  +k: {State.frames(s) == On(top, f, fs) : Frs()}, h: {Fl.State.run(j, Bs(p), Fl.Step.next{s}) == Fl.Step.next{e} : Fl.Step}, +g: N.End.right(e, x, n, q)) -> Walked(Fl.Step.next{s}, p, x, f, fs):
  match j:
    case 0n:
      +g2 = {(%Equal.sym(Fl.State, s, e, next.inj(s, e, h)) : N.End.right(_, x, n, q); g) : N.End.right(s, x, n, q)}
      end.split(~limits, s, p, x, real, n, q, f, fs, top, k, g2, S.end.step(p, x, L.whole.has(~limits, p, R.Cx.env(x), w), real, s, i, n, q, g2), frames.split(s, Bs(p), f, fs, top, k))
    case 1n+(+m):
      step.split(~limits, m, s, e, p, x, f, fs, top, k, L.in.step(~limits, p, R.Cx.env(x), w, s, i), frames.split(s, Bs(p), f, fs, top, k), h,
        +t => +top2 => i2 => k2 => h2 => runs.walked(~limits, m, t, e, p, x, w, real, n, q, f, fs, top2, i2, k2, h2, g))

def eval.kept(s: Fl.State, +x: R.Cx, +n: Nat, +f: Fl.Frame, +fs: Frs(), +top: Frs(), k: {State.frames(s) == On(top, f, fs) : Frs()}, h: S.Evals.at(s, x, n)) -> Kept(x, f, fs):
  match s:
    case Fl.State{+c, +env, +js}:
      (top, (%k : N.Stands(x, _); evals.stands(c, env, js, x, n, h)))

def alt.walked(~limits: Cfg.Limits, b: Bool, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +n: Nat, +q: Nat, +f: Fl.Frame, +fs: Frs(), +top: Frs(), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p),
  +k: {State.frames(s) == On(top, f, fs) : Frs()}, h: R.Data.if(b, N.Runs(p, x, n, q, s), S.Evals.at(s, x, n))) -> Walked(Fl.Step.next{s}, p, x, f, fs):
  match b:
    case True{}:
      (+j, (+e, (a, (_, g)))) = h
      runs.walked(~limits, j, s, e, p, x, w, real, n, q, f, fs, top, i, k, a, g)
    case False{}:
      (False{}, eval.kept(s, x, n, f, fs, top, k, h))

# the state before the value is right too
def walked.went(~limits: Cfg.Limits, b: Bool, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +f: Fl.Frame, +fs: Frs(), h: Lv.Here(Fl.Step.next{s}, p, x),
  z: R.Data.if(b, Gives(Fl.Step.next{s}, p, f, fs), Kept(x, f, fs))) -> Went(Fl.Step.next{s}, p, x, f, fs):
  match b:
    case True{}:
      (+k, (+t, (+v, (+e, l)))) = z
      (True{}, (k, (t, (v, (e, ((%e : Lv.Here(_, p, x); here.run(~limits, k, Fl.Step.next{s}, p, x, w, real, i, h)), l))))))
    case False{}:
      (False{}, z)

def went.of(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +f: Fl.Frame, +fs: Frs(), h: Lv.Here(Fl.Step.next{s}, p, x), z: Walked(Fl.Step.next{s}, p, x, f, fs)) ->
  Went(Fl.Step.next{s}, p, x, f, fs):
  (b, g) = z
  walked.went(~limits, b, s, p, x, w, real, i, f, fs, h, g)

# FACT W3: a run that is above the frame f comes to a right state that gives f a value, or K had f
def walk(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +top: Frs(), +f: Fl.Frame, +fs: Frs(), +k: {State.frames(s) == On(top, f, fs) : Frs()}, +h: Lv.Here(Fl.Step.next{s}, p, x)) ->
  Went(Fl.Step.next{s}, p, x, f, fs):
  (+n, (+q, (+b, g))) = h
  went.of(~limits, s, p, x, w, real, i, f, fs, (n, (q, (b, g))), alt.walked(~limits, b, s, p, x, w, real, n, q, f, fs, top, i, k, g))

# With the limits of the targets, so that the solver sees them
# ------------------------------------------------------------

def wasm.run(+n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, h: Lv.Right(~Tune.limits(), r, p, x)) -> Lv.Right(~Tune.limits(), Fl.State.run(n, Bs(p), r), p, x):
  right.run(~Tune.limits(), n, r, p, x, h)

def wasm.never(-p: Fs.Prog, -x: R.Cx, h: Lv.Right(~Tune.limits(), Fl.Step.wrong{}, p, x)) -> Empty:
  never(~Tune.limits(), p, x, h)

def wasm.walk(+s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~Tune.limits(), p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +top: Frs(), +f: Fl.Frame, +fs: Frs(), +k: {State.frames(s) == On(top, f, fs) : Frs()}, h: Lv.Here(Fl.Step.next{s}, p, x)) ->
  Went(Fl.Step.next{s}, p, x, f, fs):
  walk(~Tune.limits(), s, p, x, w, real, i, top, f, fs, k, h)

def spirv.run(+n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, h: Lv.Right(~Tus.limits(), r, p, x)) -> Lv.Right(~Tus.limits(), Fl.State.run(n, Bs(p), r), p, x):
  right.run(~Tus.limits(), n, r, p, x, h)

def spirv.never(-p: Fs.Prog, -x: R.Cx, h: Lv.Right(~Tus.limits(), Fl.Step.wrong{}, p, x)) -> Empty:
  never(~Tus.limits(), p, x, h)

def spirv.walk(+s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~Tus.limits(), p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +top: Frs(), +f: Fl.Frame, +fs: Frs(), +k: {State.frames(s) == On(top, f, fs) : Frs()}, h: Lv.Here(Fl.Step.next{s}, p, x)) ->
  Went(Fl.Step.next{s}, p, x, f, fs):
  walk(~Tus.limits(), s, p, x, w, real, i, top, f, fs, k, h)
