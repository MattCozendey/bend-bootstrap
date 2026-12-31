# Each turn of a session is live
# ==============================
#
# Turns.live of never_live.bend: each turn that a session of a compiled program comes to is never wrong, and each frame that it pushes goes on in the
# same way with some value. A frame that K had gets it by ../../../../Compiler/Drive/proofs/live_gift.bend. Each push uses this once, so it is here as many times as wanted
# (Gifts).

import Base
import ../../target.bend as Tg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Drive/proofs/live.bend as Lv
import ../../../../Compiler/Drive/proofs/live_gift.bend as Lg
import ../../../../Compiler/Drive/proofs/live_next.bend as Ln
import ../../../../Compiler/Drive/proofs/live_walk.bend as Lw
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/run_book.bend as B
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../Spirv/tuning.bend as Tus
import ../../../Wasm/tuning.bend as Tune
import ./cut_ok.bend as Ck
import ./never_live.bend as Nl
import ./push_kinds.bend as Pk
import ./back_kind.bend as Bk1
import ./state.bend as Sa
import ./turns_known.bend as Tk

def Bls(+p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(p)

# the gift, d times
def Gifts(~limits: Cfg.Limits, +p: Fs.Prog, d: Nat) -> Type:
  match d:
    case 0n:
      Unit
    case 1n+m:
      Ln.Gift(~limits, p) & Gifts(~limits, p, m)

# A right step is live
# --------------------

def Later(~limits: Cfg.Limits, +kd: Bool, +d: Nat, +p: Fs.Prog) -> Type:
  @+r: Fl.Step -> @+x: R.Cx -> Lv.Right(~limits, r, p, x) -> Nl.Live(kd, d, Bls(p), r)

def never(~limits: Cfg.Limits, +p: Fs.Prog, +r: Fl.Step, +x: R.Cx, h: Lv.Right(~limits, r, p, x), +n: Nat, e: {Fl.State.run(n, Bls(p), r) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  Lw.never(~limits, p, x, (%e : Lv.Right(~limits, _, p, x); Lw.right.run(~limits, n, r, p, x, h)))

def got.live(~limits: Cfg.Limits, +kd: Bool, +d: Nat, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Lw.Frs(), g: Ln.Got(~limits, p, x, f, fs), ih: Later(~limits, kd, d, p)) -> Sigma<Fl.Val, y => Nl.Live(kd, d, Bls(p), Fl.Step.ret(Bls(p), y, Con{f, fs}))>:
  (+x2, (+y, (_, h))) = g
  (y, ih(Fl.Step.ret(Bls(p), y, Con{f, fs}))(x2)(h))

# the frame that the run has pushed gets a value
def push.live(~limits: Cfg.Limits, +kd: Bool, +d: Nat, +p: Fs.Prog, +r: Fl.Step, +x: R.Cx, h: Lv.Right(~limits, r, p, x), +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Lw.Frs(), q: Nl.Asks.push(Bls(p), r, n, g, as, c, e, vs, fs),
  gift: Ln.Gift(~limits, p), ih: Later(~limits, kd, d, p)) -> Sigma<Fl.Val, y => Nl.Live(kd, d, Bls(p), Fl.Step.ret(Bls(p), y, Con{Fl.Frame{g, vs}, fs}))>:
  (_, q2) = q
  got.live(~limits, kd, d, p, x, Fl.Frame{g, vs}, fs, Ln.push(~limits, 1n+n, r, p, x, c, e, Fl.Frame{g, vs}, fs, h, q2, gift), ih)

# and with the kinds it has terms and lists of terms
def push.says(~limits: Cfg.Limits, kd: Bool, +p: Fs.Prog, +r: Fl.Step, +x: R.Cx, h: Lv.Right(~limits, r, p, x), +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Lw.Frs(), q: Nl.Asks.push(Bls(p), r, n, g, as, c, e, vs, fs)) ->
  Nl.When(kd, Sa.Levels.are_kinds(vs)):
  match kd:
    case True{}:
      (_, q2) = q
      Pk.kinds(~limits, 1n+n, r, p, x, c, e, g, vs, fs, h, q2)
    case False{}:
      Unit{}

# without the kinds nobody asks what comes back
def back.live(~limits: Cfg.Limits, kd: Bool, +d: Nat, +p: Fs.Prog, +r: Fl.Step, +x: R.Cx, +h: Lv.Right(~limits, r, p, x), +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Lw.Frs(), +m: Nat, +a2: Fl.Atom, +u: Fl.Val, +v: Fl.Val,
  +q: Nl.Asks(kd, Bls(p), r, Nl.Ask.back{n, g, as, c, e, vs, fs, m, a2, u, v}), gift: Ln.Gift(~limits, p), ih: Later(~limits, kd, d, p)) ->
  Nl.Says(kd, Nl.Ask.back{n, g, as, c, e, vs, fs, m, a2, u, v}) & Sigma<Fl.Val, y => Nl.Live(kd, d, Bls(p), Fl.Step.ret(Bls(p), y, Con{Fl.Frame{g, vs}, fs}))>:
  match kd:
    case True{}:
      (_, (q1, _)) = q
      (Bk1.term(~limits, n, g, as, c, e, vs, fs, m, a2, u, v, r, p, x, h, q), push.live(~limits, True{}, d, p, r, x, h, n, g, as, c, e, vs, fs, q1, gift, ih))
    case False{}:
      (z, _) = q
      K.ff(Nl.Says(False{}, Nl.Ask.back{n, g, as, c, e, vs, fs, m, a2, u, v}) & Sigma<Fl.Val, y => Nl.Live(False{}, d, Bls(p), Fl.Step.ret(Bls(p), y, Con{Fl.Frame{g, vs}, fs}))>, z)

def ask.live(~limits: Cfg.Limits, a: Nl.Ask, +kd: Bool, +d: Nat, +p: Fs.Prog, +r: Fl.Step, +x: R.Cx, +h: Lv.Right(~limits, r, p, x), +q: Nl.Asks(kd, Bls(p), r, a), gift: Ln.Gift(~limits, p), ih: Later(~limits, kd, d, p)) ->
  Nl.Says(kd, a) & Sigma<Fl.Val, y => Nl.Live(kd, d, Bls(p), Fl.Step.ret(Bls(p), y, Nl.Ask.frames(a)))>:
  match a:
    case Nl.Ask.wrong{+n}:
      Empty.absurd(Nl.Says(kd, Nl.Ask.wrong{n}) & Sigma<Fl.Val, y => Nl.Live(kd, d, Bls(p), Fl.Step.ret(Bls(p), y, Nil{}))>, never(~limits, p, r, x, h, n, q))
    case Nl.Ask.push{+n, +g, +as, +c, +e, +vs, +fs}:
      (push.says(~limits, kd, p, r, x, h, n, g, as, c, e, vs, fs, q), push.live(~limits, kd, d, p, r, x, h, n, g, as, c, e, vs, fs, q, gift, ih))
    case Nl.Ask.back{+n, +g, +as, +c, +e, +vs, +fs, +m, +a2, +u, +v}:
      back.live(~limits, kd, d, p, r, x, h, n, g, as, c, e, vs, fs, m, a2, u, v, q, gift, ih)

# LEMMA
def live(~limits: Cfg.Limits, d: Nat, +kd: Bool, +p: Fs.Prog, gs: Gifts(~limits, p, d), +r: Fl.Step, +x: R.Cx, +h: Lv.Right(~limits, r, p, x)) -> Nl.Live(kd, d, Bls(p), r):
  match d gs:
    case 0n _:
      +n => e => never(~limits, p, r, x, h, n, e)
    case 1n+(+m) Tuple{gift, rest}:
      +a => +q => ask.live(~limits, a, kd, m, p, r, x, h, q, gift, +r2 => +x2 => +h2 => live(~limits, m, kd, p, rest, r2, x2, h2))

# The start of a turn
# -------------------

def is_push(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{Fl.State{Fl.Code.push{_, _, _}, _, _}}:
      True{}
    case _:
      False{}

def start.push(k: Maybe<&2, Fl.Val>, +i: Tg.Bytes()) -> {is_push(Fl.Step.next{Fs.Turn.start(k, i)}) == False{} : Bool}:
  match k:
    case None{}:
      {==}
    case Some{_}:
      {==}

def is_wrong(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

def push.no(-G: Type, +s: Fl.Step, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +fs: Lw.Frs(), h: {is_push(s) == False{} : Bool}, q: {s == Fl.Step.next{Fl.State{Fl.Code.push{g, as, c}, e, fs}} : Fl.Step}) -> G:
  K.ft(G, (%q : {is_push(_) == False{} : Bool}; h))

def next.wrong(-G: Type, +s: Fl.State, q: {Fl.Step.next{s} == Fl.Step.wrong{} : Fl.Step}) -> G:
  K.ff(G, Equal.cong(Fl.Step, Bool, z => is_wrong(z), Fl.Step.next{s}, Fl.Step.wrong{}, q))

def fails.no(-G: Type, n: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, q: {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.wrong{} : Fl.Step}, l: @+m: Nat -> {Fl.State.run(m, bs, Fl.State.step(bs, s)) == Fl.Step.wrong{} : Fl.Step} -> Empty) -> G:
  match n:
    case 0n:
      next.wrong(G, s, q)
    case 1n+(+m):
      Empty.absurd(G, l(m)(q))

def back.ask(kd: Bool, +d: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, +z: {is_push(Fl.Step.next{s}) == False{} : Bool}, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Lw.Frs(), +m: Nat, +a2: Fl.Atom, +u: Fl.Val, +v: Fl.Val,
  q: Nl.Asks(kd, bs, Fl.Step.next{s}, Nl.Ask.back{0n, g, as, c, e, vs, fs, m, a2, u, v})) -> Nl.Says(kd, Nl.Ask.back{0n, g, as, c, e, vs, fs, m, a2, u, v}) & Sigma<Fl.Val, y => Nl.Live(kd, d, bs, Fl.Step.ret(bs, y, Con{Fl.Frame{g, vs}, fs}))>:
  (_, ((q1, _), _)) = q
  push.no(Nl.Says(kd, Nl.Ask.back{0n, g, as, c, e, vs, fs, m, a2, u, v}) & Sigma<Fl.Val, y => Nl.Live(kd, d, bs, Fl.Step.ret(bs, y, Con{Fl.Frame{g, vs}, fs}))>, Fl.Step.next{s}, g, as, c, e, fs, z, q1)

def step.ask(a: Nl.Ask, +kd: Bool, +d: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, +z: {is_push(Fl.Step.next{s}) == False{} : Bool}, q: Nl.Asks(kd, bs, Fl.Step.next{s}, a), l: Nl.Live(kd, 1n+d, bs, Fl.State.step(bs, s))) ->
  Nl.Says(kd, a) & Sigma<Fl.Val, y => Nl.Live(kd, d, bs, Fl.Step.ret(bs, y, Nl.Ask.frames(a)))>:
  match a:
    case Nl.Ask.wrong{0n}:
      next.wrong(Nl.Says(kd, Nl.Ask.wrong{0n}) & Sigma<Fl.Val, y => Nl.Live(kd, d, bs, Fl.Step.ret(bs, y, Nil{}))>, s, q)
    case Nl.Ask.wrong{1n+(+m)}:
      l(Nl.Ask.wrong{m})(q)
    case Nl.Ask.push{0n, +g, +as, +c, +e, +vs, +fs}:
      (q1, _) = q
      push.no(Nl.Says(kd, Nl.Ask.push{0n, g, as, c, e, vs, fs}) & Sigma<Fl.Val, y => Nl.Live(kd, d, bs, Fl.Step.ret(bs, y, Con{Fl.Frame{g, vs}, fs}))>, Fl.Step.next{s}, g, as, c, e, fs, z, q1)
    case Nl.Ask.push{1n+(+m), +g, +as, +c, +e, +vs, +fs}:
      l(Nl.Ask.push{m, g, as, c, e, vs, fs})(q)
    case Nl.Ask.back{0n, +g, +as, +c, +e, +vs, +fs, +m, +a2, +u, +v}:
      back.ask(kd, d, bs, s, z, g, as, c, e, vs, fs, m, a2, u, v, q)
    case Nl.Ask.back{1n+(+n), +g, +as, +c, +e, +vs, +fs, +m, +a2, +u, +v}:
      l(Nl.Ask.back{n, g, as, c, e, vs, fs, m, a2, u, v})(q)

# a state that is no push is live when the step after it is
def step.live(d: Nat, +kd: Bool, +bs: List<&2, Fl.Block>, +s: Fl.State, +z: {is_push(Fl.Step.next{s}) == False{} : Bool}, l: Nl.Live(kd, d, bs, Fl.State.step(bs, s))) -> Nl.Live(kd, d, bs, Fl.Step.next{s}):
  match d:
    case 0n:
      +n => q => fails.no(Empty, n, bs, s, q, l)
    case 1n+(+m):
      +a => q => step.ask(a, kd, m, bs, s, z, q, l)

# The turns
# ---------

def beside.live(~limits: Cfg.Limits, +kd: Bool, +d: Nat, +p: Fs.Prog, +k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), gs: Gifts(~limits, p, d), h: Ln.Beside(~limits, Fl.State.step(Bls(p), Fs.Turn.start(k, i)), p)) -> Nl.Live(kd, d, Bls(p), Fl.Step.next{Fs.Turn.start(k, i)}):
  (+x, g) = h
  step.live(d, kd, Bls(p), Fs.Turn.start(k, i), start.push(k, i), live(~limits, d, kd, p, gs, Fl.State.step(Bls(p), Fs.Turn.start(k, i)), x, g))

def known.live(~limits: Cfg.Limits, +kd: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +d: Nat, +k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), gs: Gifts(~limits, Pr.Book.prog(~limits, n, ds, hs), d),
  h: Tk.Known(ds, Pr.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), k)) -> Nl.Live(kd, d, Bls(Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, i)}):
  (+js, (+u, (+w, +s))) = h
  beside.live(~limits, kd, d, Pr.Book.prog(~limits, n, ds, hs), k, i, gs, Ln.first(~limits, n, ds, hs, ok, js, k, u, i, w, s))

# FACT live_gift.bend: gift, d times
def gifts(~limits: Cfg.Limits, +p: Fs.Prog, d: Nat) -> Gifts(~limits, p, d):
  match d:
    case 0n:
      Unit{}
    case 1n+(+m):
      (Lg.given(~limits, p), gifts(~limits, p, m))

def starts(~limits: Cfg.Limits, +kd: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +q: Fs.Prog, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +eq: {q == Pr.Book.prog(~limits, n, ds, hs) : Fs.Prog}, +i: Tg.Bytes(), +rs: Tk.Bs()) -> Nl.Starts(kd, Fs.Prog.blocks(q), i, rs):
  %Equal.sym(Fs.Prog, q, Pr.Book.prog(~limits, n, ds, hs), eq) : Nl.Starts(kd, Fs.Prog.blocks(_), i, rs)
  +t => +m => +us => +asked => +k => +j => +at => +d => known.live(~limits, kd, n, ds, hs, ok, d, k, j, gifts(~limits, Pr.Book.prog(~limits, n, ds, hs), d), Tk.known(~limits, n, ds, hs, ok, t, m, i, rs, us, asked, k, j, at))

# FACT: Turns.live, with the kinds (kd) and without
def turns(~limits: Cfg.Limits, +kd: Bool) -> Nl.Turns.live(~limits, kd):
  +n => +ds => +hs => +q => +p => +read => +ok => +eq => +apart => +fine => +i => +rs => starts(~limits, kd, n, ds, hs, q, ok, eq, i, rs)

# With the limits of the targets, so that the solver sees them
# ------------------------------------------------------------

def wasm.turns(+kd: Bool) -> Nl.Turns.live(~Tune.limits(), kd):
  turns(~Tune.limits(), kd)

def spirv.turns(+kd: Bool) -> Nl.Turns.live(~Tus.limits(), kd):
  turns(~Tus.limits(), kd)
