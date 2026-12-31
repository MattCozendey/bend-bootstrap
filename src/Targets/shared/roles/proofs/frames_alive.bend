# Each frame that waits in a turn goes on with some value
# =======================================================
#
# A frame waits in a run when some state of it has this frame, with other ones above and below (Sits). Alive(d, s): the run from s is never wrong, and each frame that waits in it
# goes on in the same way with some value, d times. The call above the frame may never end: K has the frame, and that is enough (../../../../Compiler/Drive/proofs/live_gift.bend). This
# is Live of never_live.bend for all frames, also those that the runtime pushes. FACT turn: each turn of a session of the program of a book is Alive.

import Base
import ../../target.bend as Tg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Drive/proofs/live.bend as Lv
import ../../../../Compiler/Drive/proofs/live_next.bend as Ln
import ../../../../Compiler/Drive/proofs/live_walk.bend as Lw
import ../../../../Compiler/Drive/proofs/prog_homes.bend as H
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/run_book.bend as B
import ../../../../Compiler/Drive/proofs/run_spec.bend as S
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../Spirv/tuning.bend as Tus
import ../../../Wasm/tuning.bend as Tune
import ./more_run.bend as M
import ./never_held.bend as Nh
import ./state.bend as Sa
import ./turns_known.bend as Tk
import ./turns_live.bend as Tl
import ./value_show.bend as Sh

def P2(-a: Data, -b: Data) -> Data:
  K.P2(a, b)

def Len(fs: Ac.Fs()) -> Nat:
  List.length(&2, Fl.Frame, fs)

def On(top: Ac.Fs(), fs: Ac.Fs()) -> Ac.Fs():
  List.append(&2, Fl.Frame, top, fs)

# Frames that wait
# ----------------

# after n steps from s the state u has the frame f on fs, below the frames top
def Sits(+bs: M.Bs(), +s: Fl.Step, +f: Fl.Frame, +fs: Ac.Fs()) -> Data:
  A.Ex(Nat, n => A.Ex(Fl.State, u => A.Ex(Ac.Fs(), top => P2({Fl.State.run(n, bs, s) == Fl.Step.next{u} : Fl.Step}, {Lw.State.frames(u) == On(top, Con{f, fs}) : Ac.Fs()}))))

def Alive(d: Nat, +bs: M.Bs(), +s: Fl.Step) -> Type:
  match d:
    case 0n:
      Nh.Safe(bs, s)
    case 1n+m:
      Nh.Safe(bs, s) & (@+f: Fl.Frame -> @+fs: Ac.Fs() -> Sits(bs, s, f, fs) -> Sigma<Fl.Val, y => Alive(m, bs, Fl.Step.ret(bs, y, Con{f, fs}))>)

def alive.safe(d: Nat, +bs: M.Bs(), +s: Fl.Step, h: Alive(d, bs, s)) -> Nh.Safe(bs, s):
  match d h:
    case 0n h0:
      h0
    case 1n+_ Tuple{a, _}:
      a

def sits.later(+n: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +f: Fl.Frame, +fs: Ac.Fs(), e: {Fl.State.run(n, bs, s) == t : Fl.Step}, h: Sits(bs, t, f, fs)) -> Sits(bs, s, f, fs):
  (+m, (+u, (+top, (q, g)))) = h
  (Nat.add(n, m), (u, (top, (Sh.run.then(n, m, bs, s, t, Fl.Step.next{u}, e, q), g))))

def alive.later(d: Nat, +n: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +e: {Fl.State.run(n, bs, s) == t : Fl.Step}, h: Alive(d, bs, s)) -> Alive(d, bs, t):
  match d h:
    case 0n w:
      Nh.later(bs, s, t, (n, e), w)
    case 1n+(+m) Tuple{w, g}:
      (Nh.later(bs, s, t, (n, e), w), +f => +fs => k => g(f)(fs)(sits.later(n, bs, s, t, f, fs, e, k)))

# A right run is Alive
# --------------------

def frames.drop(top: Ac.Fs(), +fs: Ac.Fs(), +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(H.Frames.in(On(top, fs), bk, ps))) -> R.True(H.Frames.in(fs, bk, ps)):
  match top:
    case Nil{}:
      h
    case Con{Fl.Frame{+f, +vs}, +rest}:
      frames.drop(rest, fs, bk, ps, K.and.r(Bool.and(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps)), H.Frames.in(On(rest, fs), bk, ps), h))

def deep.got(~limits: Cfg.Limits, u: Fl.State, +p: Fs.Prog, +x: R.Cx, +top: Ac.Fs(), +f: Fl.Frame, +fs: Ac.Fs(), +e: {Lw.State.frames(u) == On(top, Con{f, fs}) : Ac.Fs()}, +h: Lv.Right(~limits, Fl.Step.next{u}, p, x), gift: Ln.Gift(~limits, p)) -> Ln.Got(~limits, p, x, f, fs):
  match u:
    case Fl.State{+c, +v, +gs}:
      (+w, (+real, (+i, +g))) = h
      Ln.walk.got(~limits, Fl.State{c, v, gs}, p, x, f, fs, w, real,
        frames.drop(top, Con{f, fs}, S.Env.names(R.Cx.env(x)), S.Prog.parts(p), (%e : Ln.Named(_, x, p); Ln.state.named(c, v, gs, x, p, i))), (w, (real, (i, g))), Lw.walk(~limits, Fl.State{c, v, gs}, p, x, w, real, i, top, f, fs, e, g), gift)

def sits.got(~limits: Cfg.Limits, +p: Fs.Prog, +r: Fl.Step, +x: R.Cx, +f: Fl.Frame, +fs: Ac.Fs(), h: Lv.Right(~limits, r, p, x), k: Sits(Tl.Bls(p), r, f, fs), gift: Ln.Gift(~limits, p)) -> Ln.Got(~limits, p, x, f, fs):
  (+n, (+u, (+top, (q, e)))) = k
  deep.got(~limits, u, p, x, top, f, fs, e, (%q : Lv.Right(~limits, _, p, x); Lw.right.run(~limits, n, r, p, x, h)), gift)

def Later(~limits: Cfg.Limits, +d: Nat, +p: Fs.Prog) -> Type:
  @+r: Fl.Step -> @+x: R.Cx -> Lv.Right(~limits, r, p, x) -> Alive(d, Tl.Bls(p), r)

def got.alive(~limits: Cfg.Limits, +d: Nat, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Ac.Fs(), g: Ln.Got(~limits, p, x, f, fs), ih: Later(~limits, d, p)) -> Sigma<Fl.Val, y => Alive(d, Tl.Bls(p), Fl.Step.ret(Tl.Bls(p), y, Con{f, fs}))>:
  (+x2, (+y, (_, h))) = g
  (y, ih(Fl.Step.ret(Tl.Bls(p), y, Con{f, fs}))(x2)(h))

def right.alive(~limits: Cfg.Limits, d: Nat, +p: Fs.Prog, gs: Tl.Gifts(~limits, p, d), +r: Fl.Step, +x: R.Cx, +h: Lv.Right(~limits, r, p, x)) -> Alive(d, Tl.Bls(p), r):
  match d gs:
    case 0n _:
      +n => e => Tl.never(~limits, p, r, x, h, n, e)
    case 1n+(+m) Tuple{gift, rest}:
      (+n => e => Tl.never(~limits, p, r, x, h, n, e), +f => +fs => k => got.alive(~limits, m, p, x, f, fs, sits.got(~limits, p, r, x, f, fs, h, k, gift), +r2 => +x2 => +h2 => right.alive(~limits, m, p, rest, r2, x2, h2)))

# The start of a turn has no frame
# --------------------------------

def is_nil(fs: Ac.Fs()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def con.no(-G: Type, top: Ac.Fs(), +f: Fl.Frame, +fs: Ac.Fs(), e: {Nil{} == On(top, Con{f, fs}) : Ac.Fs()}) -> G:
  match top:
    case Nil{}:
      K.ft(G, Equal.cong(Ac.Fs(), Bool, z => is_nil(z), Nil{}, Con{f, fs}, e))
    case Con{+g, +rest}:
      K.ft(G, Equal.cong(Ac.Fs(), Bool, z => is_nil(z), Nil{}, Con{g, On(rest, Con{f, fs})}, e))

def next.inj(+u: Fl.State, +v: Fl.State, e: {Fl.Step.next{u} == Fl.Step.next{v} : Fl.Step}) -> {u == v : Fl.State}:
  Lw.next.inj(u, v, e)

# a state with no frame at first
def bare.sits(n: Nat, -G: Type, +bs: M.Bs(), +s: Fl.State, +u: Fl.State, +top: Ac.Fs(), +f: Fl.Frame, +fs: Ac.Fs(), +z: {Lw.State.frames(s) == Nil{} : Ac.Fs()}, q: {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.next{u} : Fl.Step}, e: {Lw.State.frames(u) == On(top, Con{f, fs}) : Ac.Fs()},
  k: Sits(bs, Fl.State.step(bs, s), f, fs) -> G) -> G:
  match n:
    case 0n:
      con.no(G, top, f, fs, Equal.trans(Ac.Fs(), Nil{}, Lw.State.frames(s), On(top, Con{f, fs}), Equal.sym(Ac.Fs(), Lw.State.frames(s), Nil{}, z), Equal.trans(Ac.Fs(), Lw.State.frames(s), Lw.State.frames(u), On(top, Con{f, fs}), Equal.cong(Fl.State, Ac.Fs(), x => Lw.State.frames(x), s, u, next.inj(s, u, q)), e)))
    case 1n+(+m):
      k((m, (u, (top, (q, e)))))

def sits.bare(-G: Type, +bs: M.Bs(), +s: Fl.State, +f: Fl.Frame, +fs: Ac.Fs(), +z: {Lw.State.frames(s) == Nil{} : Ac.Fs()}, h: Sits(bs, Fl.Step.next{s}, f, fs), k: Sits(bs, Fl.State.step(bs, s), f, fs) -> G) -> G:
  (+n, (+u, (+top, (q, e)))) = h
  bare.sits(n, G, bs, s, u, top, f, fs, z, q, e, k)

def step.alive(d: Nat, +bs: M.Bs(), +s: Fl.State, +z: {Lw.State.frames(s) == Nil{} : Ac.Fs()}, h: Alive(d, bs, Fl.State.step(bs, s))) -> Alive(d, bs, Fl.Step.next{s}):
  match d h:
    case 0n w:
      +n => q => Tl.fails.no(Empty, n, bs, s, q, w)
    case 1n+(+m) Tuple{w, g}:
      (+n => q => Tl.fails.no(Empty, n, bs, s, q, w), +f => +fs => k => sits.bare(Sigma<Fl.Val, y => Alive(m, bs, Fl.Step.ret(bs, y, Con{f, fs}))>, bs, s, f, fs, z, k, g(f)(fs)))

def start.bare(k: Maybe<&2, Fl.Val>, +i: Tg.Bytes()) -> {Lw.State.frames(Fs.Turn.start(k, i)) == Nil{} : Ac.Fs()}:
  match k:
    case None{}:
      {==}
    case Some{_}:
      {==}

def beside.alive(~limits: Cfg.Limits, +d: Nat, +p: Fs.Prog, +k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), h: Ln.Beside(~limits, Fl.State.step(Tl.Bls(p), Fs.Turn.start(k, i)), p)) -> Alive(d, Tl.Bls(p), Fl.Step.next{Fs.Turn.start(k, i)}):
  (+x, g) = h
  step.alive(d, Tl.Bls(p), Fs.Turn.start(k, i), start.bare(k, i), right.alive(~limits, d, p, Tl.gifts(~limits, p, d), Fl.State.step(Tl.Bls(p), Fs.Turn.start(k, i)), x, g))

def known.alive(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +d: Nat, +k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), h: Tk.Known(ds, Pr.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), k)) ->
  Alive(d, Tl.Bls(Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, i)}):
  (+js, (+u, (+w, +s))) = h
  beside.alive(~limits, d, Pr.Book.prog(~limits, n, ds, hs), k, i, Ln.first(~limits, n, ds, hs, ok, js, k, u, i, w, s))

# FACT: the turn t of a session of the program of a book, with the inputs rs after i
def turn(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: Sa.Turns.at(t, m, Tl.Bls(Pr.Book.prog(~limits, n, ds, hs)), None{}, i, rs, us, asked, k, j), +d: Nat) -> Alive(d, Tl.Bls(Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  known.alive(~limits, n, ds, hs, ok, d, k, j, Tk.known(~limits, n, ds, hs, ok, t, m, i, rs, us, asked, k, j, at))

# with the limits of the targets, so that the solver sees them
def wasm.turn(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: Sa.Turns.at(t, m, Tl.Bls(Pr.Book.prog(~Tune.limits(), n, ds, hs)), None{}, i, rs, us, asked, k, j), +d: Nat) -> Alive(d, Tl.Bls(Pr.Book.prog(~Tune.limits(), n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  turn(~Tune.limits(), n, ds, hs, ok, i, rs, t, m, us, asked, k, j, at, d)

def spirv.turn(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tus.limits(), n, ds, hs), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: Sa.Turns.at(t, m, Tl.Bls(Pr.Book.prog(~Tus.limits(), n, ds, hs)), None{}, i, rs, us, asked, k, j), +d: Nat) -> Alive(d, Tl.Bls(Pr.Book.prog(~Tus.limits(), n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  turn(~Tus.limits(), n, ds, hs, ok, i, rs, t, m, us, asked, k, j, at, d)
