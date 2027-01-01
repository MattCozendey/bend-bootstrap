# The kinds of a frame that a right run pushes
# ============================================
#
# For Turns.live of never_live.bend with the kinds. The walk of ../../../../Compiler/Drive/proofs/live_walk.bend goes on from the push: K had the frame, or the run comes to
# the end of a block that hands a value to it, and K has it there. kinds_den.bend gives the kinds of a frame that K has. FACT kinds: each level of the frame is a term or a
# list of terms.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/over_run.bend as Ov
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/den.bend as D
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/run.bend as N
import ../../../../Compiler/Drive/proofs/run_long.bend as L
import ../../../../Compiler/Drive/proofs/run_spec.bend as S
import ../../../../Compiler/Drive/proofs/val_kit.bend as Vk
import ../../../../Compiler/Drive/proofs/live.bend as Lv
import ../../../../Compiler/Drive/proofs/live_gift.bend as Lg
import ../../../../Compiler/Drive/proofs/live_walk.bend as Lw
import ../../../Spirv/tuning.bend as Tus
import ../../../Wasm/tuning.bend as Tune
import ./kinds_den.bend as Kd
import ./state.bend as Sa

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Kinds(+vs: Fl.Val) -> Data:
  T(Sa.Levels.are_kinds(vs))

# K has the frame
# ---------------

def below.kinds(+E: D.Env, -b: Bool, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), -kf: Kd.Fs(), h: N.Below(E, b, Con{Fl.Frame{g, vs}, fs}, kf)) -> Kinds(vs):
  (d, _) = h
  Kd.frame(E, g, vs, fs, kf, d)

def part.kinds(+E: D.Env, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), -kf: Kd.Fs(), h: Lg.Part(E, Fl.Frame{g, vs}, fs, kf)) -> Kinds(vs):
  (+gs, (_, (d, _))) = h
  Kd.frame(E, g, vs, fs, gs, d)

def kept.kinds(+x: R.Cx, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: Lw.Kept(x, Fl.Frame{g, vs}, fs)) -> Kinds(vs):
  (+top, (+kf, ((d, t), _))) = h
  +E = R.Cx.env(x)
  part.kinds(E, g, vs, fs, kf, Lg.stack.part(top, E, Fl.Frame{g, vs}, fs, kf, N.Stack.top(E, List.append(&2, Fl.Frame, top, Con{Fl.Frame{g, vs}, fs})), d, t))

# The block of the frame starts
# -----------------------------

def tail.kinds(+v: Fl.Val, +vs: Fl.Val, h: Kinds(Fl.Val.con{v, vs})) -> Kinds(vs):
  Vk.and.r(Bool.or(Fl.Val.is_term(v), Sa.Val.is_list(v)), Sa.Levels.are_kinds(vs), h)

def step.use(ok: Bool, -v: Unit -> Maybe<&2, Cd.Step>, -s: Cd.Step, h: {D.Step.when(ok, v) == Some{s} : Maybe<&2, Cd.Step>}) -> T(ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      Vk.none.some(Cd.Step, T(False{}), s, h)

def pos.kinds(ys: Maybe<&2, Cd.Val>, +l: D.Fit, +b: Dr.Body, +t: Dr.Tab, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: Kd.Fs(), +E: D.Env, -s: Cd.Step, e: {D.Val.den(E, env) == ys : Maybe<&2, Cd.Val>}, h: {D.Tpl.pos.of(ys, l, b, t, kd, env, kf) == Some{s} : Maybe<&2, Cd.Step>}) -> Kinds(env):
  match ys:
    case Some{+xs}:
      Kd.vals(l, env, E, xs, e, Vk.and.l(D.Vals.fit(l, xs), D.Tab.fits(False{}, t, env), step.use(Bool.and(D.Vals.fit(l, xs), D.Tab.fits(False{}, t, env)), u => D.Body.pos(b, kd, D.Tab.eval(kd, t, D.Rho.of(xs)), kf), s, h)))
    case None{}:
      Vk.none.some(Cd.Step, Kinds(env), s, h)

def place.kinds(t: Dr.Tpl, +l: D.Fit, +x: R.Cx, +n: Nat, +env: Fl.Val, +kf: Kd.Fs(), h: N.Place(l, t, x, n, env, kf)) -> Kinds(env):
  match t:
    case Dr.Tpl{+w, +b, +t2, _}:
      (a, _) = h
      +E = R.Cx.env(x)
      pos.kinds(D.Val.den(E, env), D.Fit.start(l, w), b, t2, D.Env.defs(E), env, kf, E, R.Cx.at(x, n), {==}, a)

def enters.kinds(+g: Nt.Fn, -w: Fl.Way, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, -fs: Lw.Frs(), h: N.Enters(g, w, x, n, q, env, fs)) -> Kinds(env):
  (+t, (+m, (+kf, (_, (_, (_, (_, (p, _)))))))) = h
  place.kinds(t, D.Fn.gets(R.Cx.env(x), g), x, m, env, kf, p)

# An end of a block on the frame
# ------------------------------

def alt.kinds(b: Bool, +x: R.Cx, -n: Nat, -q: Nat, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: R.Data.if(b, N.Rets(x, n, v, Con{Fl.Frame{g, vs}, fs}), N.Pops(Con{Fl.Frame{g, vs}, fs}, x, n, q, v))) -> Kinds(vs):
  match b:
    case True{}:
      (_, (+kf, (+l, (_, (_, (d, _)))))) = h
      below.kinds(R.Cx.env(x), l, g, vs, fs, kf, d)
    case False{}:
      tail.kinds(v, vs, enters.kinds(g, Fl.Way.frame{}, x, n, q, Fl.Val.con{v, vs}, fs, h))

def end.kinds(c: Fl.Code, +env: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +x: R.Cx, -n: Nat, -q: Nat, z: T(Ov.Is.end(c)), h: N.End.right(Fl.State{c, env, Con{Fl.Frame{g, vs}, fs}}, x, n, q)) -> Kinds(vs):
  match c:
    case Fl.Code.ret{_}:
      (+v, (_, (b, a))) = h
      alt.kinds(b, x, n, q, v, g, vs, fs, a)
    case Fl.Code.eval{_}:
      (_, (+kf, (_, (d, _)))) = h
      below.kinds(R.Cx.env(x), False{}, g, vs, fs, kf, d)
    case Fl.Code.apply{_, _, _}:
      (_, (_, (+kf, (_, (_, (_, (d, _))))))) = h
      below.kinds(R.Cx.env(x), False{}, g, vs, fs, kf, d)
    case Fl.Code.min{_, _}:
      (_, (_, (+kf, (_, (_, (d, _)))))) = h
      below.kinds(R.Cx.env(x), False{}, g, vs, fs, kf, d)
    case Fl.Code.op{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.push{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.open{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.split{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.unpair{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.pair{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.data{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.rfl{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.mat{_, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.norm{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.more{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.num{_, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.test{_, _, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.len{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.at{_, _, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.app{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.jump{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.stuck{}:
      K.ff(Kinds(vs), z)

# such an end leaves the block, but the runtime's join of a list, whose frame has no level
# ----------------------------------------------------------------------------------------

def three.kinds(+k: List<&2, Word(8n)>, vs: Fl.Val, +fs: Lw.Frs(), h: T(N.Frames.join(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, vs}, fs}))) -> Kinds(vs):
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+a}:
      K.ff(Kinds(Fl.Val.lab{a}), h)
    case Fl.Val.rfl{}:
      K.ff(Kinds(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}:
      K.ff(Kinds(Fl.Val.opq{}), h)
    case Fl.Val.tup{+a, +b, +c}:
      K.ff(Kinds(Fl.Val.tup{a, b, c}), h)
    case Fl.Val.ctor{+a, +b}:
      K.ff(Kinds(Fl.Val.ctor{a, b}), h)
    case Fl.Val.nat{+a}:
      K.ff(Kinds(Fl.Val.nat{a}), h)
    case Fl.Val.u32{+a}:
      K.ff(Kinds(Fl.Val.u32{a}), h)
    case Fl.Val.word{+a, +b}:
      K.ff(Kinds(Fl.Val.word{a, b}), h)
    case Fl.Val.odd{+a}:
      K.ff(Kinds(Fl.Val.odd{a}), h)
    case Fl.Val.fun{+a, +b}:
      K.ff(Kinds(Fl.Val.fun{a, b}), h)
    case Fl.Val.exp{+a, +b}:
      K.ff(Kinds(Fl.Val.exp{a, b}), h)
    case Fl.Val.con{+a, +b}:
      K.ff(Kinds(Fl.Val.con{a, b}), h)

def join.kinds(g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: T(N.Frames.join(Con{Fl.Frame{g, vs}, fs}))) -> Kinds(vs):
  match g:
    case Nt.Fn.def{Nt.Side.tree{}, +k, 3n}:
      three.kinds(k, vs, fs, h)
    case Nt.Fn.rt{_}:
      K.ff(Kinds(vs), h)
    case Nt.Fn.def{Nt.Side.call{}, _, _}:
      K.ff(Kinds(vs), h)
    case Nt.Fn.def{Nt.Side.value{}, _, _}:
      K.ff(Kinds(vs), h)
    case Nt.Fn.def{Nt.Side.tree{}, _, 0n}:
      K.ff(Kinds(vs), h)
    case Nt.Fn.def{Nt.Side.tree{}, _, 1n}:
      K.ff(Kinds(vs), h)
    case Nt.Fn.def{Nt.Side.tree{}, _, 2n}:
      K.ff(Kinds(vs), h)
    case Nt.Fn.def{Nt.Side.tree{}, _, 4n+_}:
      K.ff(Kinds(vs), h)

def stays.kinds(c: Fl.Code, +env: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), z: T(Ov.Is.end(c)), h: T(N.State.stays(Fl.State{c, env, Con{Fl.Frame{g, vs}, fs}}))) -> Kinds(vs):
  match c:
    case Fl.Code.ret{_}:
      join.kinds(g, vs, fs, h)
    case Fl.Code.eval{_}:
      K.ff(Kinds(vs), h)
    case Fl.Code.apply{_, _, _}:
      K.ff(Kinds(vs), h)
    case Fl.Code.min{_, _}:
      K.ff(Kinds(vs), h)
    case Fl.Code.op{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.push{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.open{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.split{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.unpair{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.pair{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.data{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.rfl{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.mat{_, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.norm{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.more{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.num{_, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.test{_, _, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.len{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.at{_, _, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.app{_, _, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.jump{_, _}:
      K.ff(Kinds(vs), z)
    case Fl.Code.stuck{}:
      K.ff(Kinds(vs), z)

def runs.kinds(j: Nat, +c: Fl.Code, +env: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +x: R.Cx, +p: Fs.Prog, -n: Nat, -q: Nat, +e: Fl.State, z: T(Ov.Is.end(c)), a: {Fl.State.run(j, Fs.Prog.blocks(p), Fl.Step.next{Fl.State{c, env, Con{Fl.Frame{g, vs}, fs}}}) == Fl.Step.next{e} : Fl.Step},
  i: R.True(N.Inner(j, Fs.Prog.blocks(p), Fl.Step.next{Fl.State{c, env, Con{Fl.Frame{g, vs}, fs}}})), h: N.End.right(e, x, n, q)) -> Kinds(vs):
  match j:
    case 0n:
      end.kinds(c, env, g, vs, fs, x, n, q, z, (%Equal.sym(Fl.State, Fl.State{c, env, Con{Fl.Frame{g, vs}, fs}}, e, Lw.next.inj(Fl.State{c, env, Con{Fl.Frame{g, vs}, fs}}, e, a)) : N.End.right(_, x, n, q); h))
    case 1n+(+k):
      +s = {Fl.State{c, env, Con{Fl.Frame{g, vs}, fs}} : Fl.State}
      stays.kinds(c, env, g, vs, fs, z, Vk.and.l(N.State.stays(s), N.Inner(k, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), s)), i))

def side.kinds(b: Bool, t: Fl.State, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +x: R.Cx, +p: Fs.Prog, +n: Nat, +q: Nat, +e: {Lw.State.frames(t) == Con{Fl.Frame{g, vs}, fs} : Lw.Frs()}, z: T(Ov.Is.end(Lw.State.code(t))), h: R.Data.if(b, N.Runs(p, x, n, q, t), S.Evals.at(t, x, n))) -> Kinds(vs):
  match b t:
    case True{} Fl.State{+c, +env, +js}:
      (+j, (+d, (a, ((_, i), k)))) = h
      runs.kinds(j, c, env, g, vs, fs, x, p, n, q, d, z, (%e : {Fl.State.run(j, Fs.Prog.blocks(p), Fl.Step.next{Fl.State{c, env, _}}) == Fl.Step.next{d} : Fl.Step}; a), (%e : R.True(N.Inner(j, Fs.Prog.blocks(p), Fl.Step.next{Fl.State{c, env, _}})); i), k)
    case False{} Fl.State{+c, +env, +js}:
      kept.kinds(x, g, vs, fs, Lw.eval.kept(Fl.State{c, env, js}, x, n, Fl.Frame{g, vs}, fs, Nil{}, e, h))

def here.kinds(+t: Fl.State, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +x: R.Cx, +p: Fs.Prog, e: {Lw.State.frames(t) == Con{Fl.Frame{g, vs}, fs} : Lw.Frs()}, z: T(Ov.Is.end(Lw.State.code(t))), h: Lv.Here(Fl.Step.next{t}, p, x)) -> Kinds(vs):
  (+n, (+q, (b, a))) = h
  side.kinds(b, t, g, vs, fs, x, p, n, q, e, z, a)

# The run
# -------

def went.kinds(b: Bool, -r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: R.Data.if(b, Lw.Comes(r, p, x, Fl.Frame{g, vs}, fs), Lw.Kept(x, Fl.Frame{g, vs}, fs))) -> Kinds(vs):
  match b:
    case True{}:
      (_, (+t, (_, (_, (a, (e, (z, _))))))) = h
      here.kinds(t, g, vs, fs, x, p, e, z, a)
    case False{}:
      kept.kinds(x, g, vs, fs, h)

def walk.kinds(+s: Fl.State, +p: Fs.Prog, +x: R.Cx, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: Lw.Went(Fl.Step.next{s}, p, x, Fl.Frame{g, vs}, fs)) -> Kinds(vs):
  (b, a) = h
  went.kinds(b, Fl.Step.next{s}, p, x, g, vs, fs, a)

def right.kinds(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +e: {Lw.State.frames(s) == Con{Fl.Frame{g, vs}, fs} : Lw.Frs()}, h: Lv.Right(~limits, Fl.Step.next{s}, p, x)) -> Kinds(vs):
  (+w, (+real, (+i, +a))) = h
  walk.kinds(s, p, x, g, vs, fs, Lw.walk(~limits, s, p, x, w, real, i, Nil{}, Fl.Frame{g, vs}, fs, e, a))

# FACT: the frame on top of a right run
def kinds(~limits: Cfg.Limits, +n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +c: Fl.Code, +e: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: Lv.Right(~limits, r, p, x),
  q: {Fl.State.run(n, Fs.Prog.blocks(p), r) == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, vs}, fs}}} : Fl.Step}) -> Kinds(vs):
  right.kinds(~limits, Fl.State{c, e, Con{Fl.Frame{g, vs}, fs}}, p, x, g, vs, fs, {==}, (%q : Lv.Right(~limits, _, p, x); Lw.right.run(~limits, n, r, p, x, h)))

# With the limits of the targets, so that the solver sees them
# ------------------------------------------------------------

def wasm.kinds(+n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +c: Fl.Code, +e: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: Lv.Right(~Tune.limits(), r, p, x),
  q: {Fl.State.run(n, Fs.Prog.blocks(p), r) == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, vs}, fs}}} : Fl.Step}) -> Kinds(vs):
  kinds(~Tune.limits(), n, r, p, x, c, e, g, vs, fs, h, q)

def spirv.kinds(+n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +c: Fl.Code, +e: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: Lv.Right(~Tus.limits(), r, p, x),
  q: {Fl.State.run(n, Fs.Prog.blocks(p), r) == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, vs}, fs}}} : Fl.Step}) -> Kinds(vs):
  kinds(~Tus.limits(), n, r, p, x, c, e, g, vs, fs, h, q)
