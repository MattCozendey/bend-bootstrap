# Drive: a frame of a run that is right goes on
# =============================================
#
# The program is right (live.bend) and has just pushed the frame f. FACT push: with some value for f it goes on, and is right again. The run gives this value itself, or K
# had the frame f; then it is the value of Gift, THE PREMISE here. FACT first: after its first step each turn of a session is right.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Ktp
import ../../../Book/impl.bend as Bk
import ../../../Targets/Spirv/tuning.bend as Tus
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../Code/impl.bend as Cd
import ../../Build/program.bend as Bp
import ../../Naive/turns.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Select/proofs/run_flow.bend as Rf
import ./den.bend as D
import ./live.bend as Lv
import ./live_walk.bend as Lw
import ./prog_homes.bend as H
import ./rel.bend as R
import ./run.bend as N
import ./run_book.bend as B
import ./run_long.bend as L
import ./run_spec.bend as S
import ./run_turn.bend as U

# The gift
# --------

# with some value for the frame f the program is right beside a run of K, of the same book as x
def Got(~limits: Cfg.Limits, -p: Fs.Prog, -x: R.Cx, -f: Fl.Frame, -fs: Lw.Frs()) -> Data:
  Sigma<&2, &2, R.Cx, x2 => Sigma<&2, &2, Fl.Val, y => R.P2({R.Cx.env(x2) == R.Cx.env(x) : D.Env}, Lv.Right(~limits, Fl.Step.ret(Fs.Prog.blocks(p), y, Con{f, fs}), p, x2))>>

# the program has all that the frames fs name
def Named(-fs: Lw.Frs(), -x: R.Cx, -p: Fs.Prog) -> Data:
  R.True(H.Frames.in(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)))

# THE PREMISE: a frame that K had gets such a value
def Gift(~limits: Cfg.Limits, +p: Fs.Prog) -> Type:
  @+x: R.Cx -> @+w: L.Whole(~limits, p, R.Cx.env(x)) -> @+real: N.Real(x) -> @+top: Lw.Frs() -> @+f: Fl.Frame -> @+fs: Lw.Frs() -> @+i: Named(Con{f, fs}, x, p) -> @+h: N.Stands(x, List.append(&2, Fl.Frame, top, Con{f, fs})) ->
    Got(~limits, p, x, f, fs)

# After a push
# ------------

def state.named(+c: Fl.Code, +e: Fl.Val, +fs: Lw.Frs(), +x: R.Cx, +p: Fs.Prog, h: L.In(Fl.Step.next{Fl.State{c, e, fs}}, R.Cx.env(x), p)) -> Named(fs, x, p):
  +bk = S.Env.names(R.Cx.env(x))
  +ps = S.Prog.parts(p)
  +g = {(%H.state.in(Fl.State{c, e, fs}, bk, ps) : R.True(_); h) : R.True(H.State.in(Fl.State{c, e, fs}, bk, ps))}
  Ktp.and.r(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps), Ktp.and.r(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), g))

# the step after a run
def step.run(+k: Nat, +p: Fs.Prog, +s: Fl.State, +t: Fl.State, -r: Fl.Step, e: {Fl.State.run(k, Fs.Prog.blocks(p), Fl.Step.next{s}) == Fl.Step.next{t} : Fl.Step}, g: {Fl.State.step(Fs.Prog.blocks(p), t) == r : Fl.Step}) -> {Fl.State.run(Nat.add(k, 1n), Fs.Prog.blocks(p), Fl.Step.next{s}) == r : Fl.Step}:
  +bs = Fs.Prog.blocks(p)
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(k, 1n), bs, Fl.Step.next{s}), Fl.State.run(1n, bs, Fl.State.run(k, bs, Fl.Step.next{s})), r, Rf.run.add(k, 1n, bs, Fl.Step.next{s}), (%Equal.sym(Fl.Step, Fl.State.run(k, bs, Fl.Step.next{s}), Fl.Step.next{t}, e) : {Fl.State.run(1n, bs, _) == r : Fl.Step}; g))

def walked.got(~limits: Cfg.Limits, b: Bool, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Lw.Frs(), +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), i: Named(Con{f, fs}, x, p), h: Lv.Right(~limits, Fl.Step.next{s}, p, x),
  z: R.Data.if(b, Lw.Comes(Fl.Step.next{s}, p, x, f, fs), Lw.Kept(x, f, fs)), gift: Gift(~limits, p)) -> Got(~limits, p, x, f, fs):
  match b:
    case True{}:
      (+k, (+t, (+v, (+e, (_, (_, (_, +g))))))) = z
      (x, (v, ({==}, (%step.run(k, p, s, t, Fl.Step.ret(Fs.Prog.blocks(p), v, Con{f, fs}), e, g) : Lv.Right(~limits, _, p, x); Lw.right.run(~limits, Nat.add(k, 1n), Fl.Step.next{s}, p, x, h)))))
    case False{}:
      (+top, st) = z
      gift(x)(w)(real)(top)(f)(fs)(i)(st)

def walk.got(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Lw.Frs(), +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), i: Named(Con{f, fs}, x, p), h: Lv.Right(~limits, Fl.Step.next{s}, p, x), z: Lw.Went(Fl.Step.next{s}, p, x, f, fs), gift: Gift(~limits, p)) ->
  Got(~limits, p, x, f, fs):
  (+b, g) = z
  walked.got(~limits, b, s, p, x, f, fs, w, real, i, h, g, gift)

def right.got(~limits: Cfg.Limits, +c: Fl.Code, +e: Fl.Val, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Lw.Frs(), +h: Lv.Right(~limits, Fl.Step.next{Fl.State{c, e, Con{f, fs}}}, p, x), gift: Gift(~limits, p)) -> Got(~limits, p, x, f, fs):
  (+w, (+real, (+i, +g))) = h
  walk.got(~limits, Fl.State{c, e, Con{f, fs}}, p, x, f, fs, w, real, state.named(c, e, Con{f, fs}, x, p, i), (w, (real, (i, g))), Lw.walk(~limits, Fl.State{c, e, Con{f, fs}}, p, x, w, real, i, Nil{}, f, fs, {==}, g), gift)

# FACT: a right run comes to a state with the frame f on top. With some value for f it goes on right
def push(~limits: Cfg.Limits, +n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Lw.Frs(), h: Lv.Right(~limits, r, p, x), +q: {Fl.State.run(n, Fs.Prog.blocks(p), r) == Fl.Step.next{Fl.State{c, e, Con{f, fs}}} : Fl.Step}, gift: Gift(~limits, p)) ->
  Got(~limits, p, x, f, fs):
  right.got(~limits, c, e, p, x, f, fs, (%q : Lv.Right(~limits, _, p, x); Lw.right.run(~limits, n, r, p, x, h)), gift)

# The first step of a turn
# ------------------------

# some run of K is beside the step r
def Beside(~limits: Cfg.Limits, -r: Fl.Step, -p: Fs.Prog) -> Data:
  Sigma<&2, &2, R.Cx, x => Lv.Right(~limits, r, p, x)>

def first.at(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +p: Fs.Prog, +w: L.Whole(~limits, p, D.Env{ds, ts}), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds), +h: B.Waiting(k, u, D.Env{ds, ts}, p),
  b: U.First(ds, ts, p, k, u, i)) -> Beside(~limits, Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p):
  +x = U.Turn.x(ds, ts, u, i)
  +w2 = {U.whole.x(~limits, ds, ts, u, i, p, w) : L.Whole(~limits, p, R.Cx.env(U.Turn.x(ds, ts, u, i)))}
  +real = {U.turn.real(ds, ts, js, u, i, ws) : N.Real(U.Turn.x(ds, ts, u, i))}
  (x, (w2, (real, (U.first.in(~limits, ds, ts, p, w, k, u, i, h), Lw.right.here(~limits, Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, x, w2, real, 0n, 8n, b)))))

# E and p are variables here, as in run_turn.bend
def first.env(~limits: Cfg.Limits, E: D.Env, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +d: {D.Env.book(E) == ds : List<&2, Bk.Def>}, +w: L.Whole(~limits, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds), +h: B.Waiting(k, u, E, p),
  +b: S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p, B.Turn.cx(E, u, i), 0n, 8n)) -> Beside(~limits, Fl.State.step(Fs.Prog.blocks(p), Fs.Turn.start(k, i)), p):
  match E:
    case D.Env{+ds2, +ts}:
      first.at(~limits, ds2, ts, p, w, js, k, u, i, (%Equal.sym(List<&2, Bk.Def>, ds2, ds, d) : Nu.Waits(js, u, _); ws), h, b)

# FACT: a turn of the program of a book is right after its first step
def first(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, B.Book.env(~limits, n, ds, hs), Bp.Book.prog(~limits, n, ds, hs))) -> Beside(~limits, Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), Fs.Turn.start(k, i)), Bp.Book.prog(~limits, n, ds, hs)):
  first.env(~limits, B.Book.env(~limits, n, ds, hs), ds, Bp.Book.prog(~limits, n, ds, hs), U.book.defs(~limits, n, ds, hs), U.book.whole(~limits, n, ds, hs, ok), js, k, u, i, ws, h, B.turn.begins(~limits, n, ds, hs, ok, js, k, u, ws, h, i))

# With the limits of the targets, so that the solver sees them
# ------------------------------------------------------------

def wasm.push(+n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Lw.Frs(), h: Lv.Right(~Tune.limits(), r, p, x), +q: {Fl.State.run(n, Fs.Prog.blocks(p), r) == Fl.Step.next{Fl.State{c, e, Con{f, fs}}} : Fl.Step}, gift: Gift(~Tune.limits(), p)) ->
  Got(~Tune.limits(), p, x, f, fs):
  push(~Tune.limits(), n, r, p, x, c, e, f, fs, h, q, gift)

def wasm.first(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, B.Book.env(~Tune.limits(), n, ds, hs), Bp.Book.prog(~Tune.limits(), n, ds, hs))) -> Beside(~Tune.limits(), Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(~Tune.limits(), n, ds, hs)), Fs.Turn.start(k, i)), Bp.Book.prog(~Tune.limits(), n, ds, hs)):
  first(~Tune.limits(), n, ds, hs, ok, js, k, u, i, ws, h)

def spirv.push(+n: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Lw.Frs(), h: Lv.Right(~Tus.limits(), r, p, x), +q: {Fl.State.run(n, Fs.Prog.blocks(p), r) == Fl.Step.next{Fl.State{c, e, Con{f, fs}}} : Fl.Step}, gift: Gift(~Tus.limits(), p)) ->
  Got(~Tus.limits(), p, x, f, fs):
  push(~Tus.limits(), n, r, p, x, c, e, f, fs, h, q, gift)

def spirv.first(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~Tus.limits(), n, ds, hs), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +ws: Nu.Waits(js, u, ds),
  +h: B.Waiting(k, u, B.Book.env(~Tus.limits(), n, ds, hs), Bp.Book.prog(~Tus.limits(), n, ds, hs))) -> Beside(~Tus.limits(), Fl.State.step(Fs.Prog.blocks(Bp.Book.prog(~Tus.limits(), n, ds, hs)), Fs.Turn.start(k, i)), Bp.Book.prog(~Tus.limits(), n, ds, hs)):
  first(~Tus.limits(), n, ds, hs, ok, js, k, u, i, ws, h)
