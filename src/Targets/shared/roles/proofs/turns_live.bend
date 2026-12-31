# Each turn of a session is live
# ==============================
#
# Turns.live of never_live.bend without the kinds: each turn that a session of a compiled program comes to is never wrong, and each frame that it pushes goes on in the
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
import ./state.bend as Sa
import ./steps.bend as Sp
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

def Later(~limits: Cfg.Limits, +d: Nat, +p: Fs.Prog) -> Type:
  @+r: Fl.Step -> @+x: R.Cx -> Lv.Right(~limits, r, p, x) -> Nl.Live(False{}, d, Bls(p), r)

def never(~limits: Cfg.Limits, +p: Fs.Prog, +r: Fl.Step, +x: R.Cx, h: Lv.Right(~limits, r, p, x), +n: Nat, e: {Fl.State.run(n, Bls(p), r) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  Lw.never(~limits, p, x, (%e : Lv.Right(~limits, _, p, x); Lw.right.run(~limits, n, r, p, x, h)))

def got.live(~limits: Cfg.Limits, +d: Nat, +p: Fs.Prog, +x: R.Cx, +f: Fl.Frame, +fs: Lw.Frs(), g: Ln.Got(~limits, p, x, f, fs), ih: Later(~limits, d, p)) -> Sigma<Fl.Val, y => Nl.Live(False{}, d, Bls(p), Fl.Step.ret(Bls(p), y, Con{f, fs}))>:
  (+x2, (+y, (_, h))) = g
  (y, ih(Fl.Step.ret(Bls(p), y, Con{f, fs}))(x2)(h))

def ask.live(~limits: Cfg.Limits, a: Nl.Ask, +d: Nat, +p: Fs.Prog, +r: Fl.Step, +x: R.Cx, h: Lv.Right(~limits, r, p, x), q: Nl.Asks(False{}, Bls(p), r, a), gift: Ln.Gift(~limits, p), ih: Later(~limits, d, p)) ->
  Nl.Says(False{}, a) & Sigma<Fl.Val, y => Nl.Live(False{}, d, Bls(p), Fl.Step.ret(Bls(p), y, Nl.Ask.frames(a)))>:
  match a:
    case Nl.Ask.wrong{+n}:
      Empty.absurd(Nl.Says(False{}, Nl.Ask.wrong{n}) & Sigma<Fl.Val, y => Nl.Live(False{}, d, Bls(p), Fl.Step.ret(Bls(p), y, Nil{}))>, never(~limits, p, r, x, h, n, q))
    case Nl.Ask.push{+n, +g, +as, +c, +e, +vs, +fs}:
      (_, q2) = q
      (Unit{}, got.live(~limits, d, p, x, Fl.Frame{g, vs}, fs, Ln.push(~limits, 1n+n, r, p, x, c, e, Fl.Frame{g, vs}, fs, h, q2, gift), ih))
    case Nl.Ask.back{+n, +g, +as, +c, +e, +vs, +fs, +hs, +m, +v}:
      (z, _) = q
      K.ff(Nl.Says(False{}, Nl.Ask.back{n, g, as, c, e, vs, fs, hs, m, v}) & Sigma<Fl.Val, y => Nl.Live(False{}, d, Bls(p), Fl.Step.ret(Bls(p), y, Con{Fl.Frame{g, vs}, fs}))>, z)

# LEMMA
def live(~limits: Cfg.Limits, d: Nat, +p: Fs.Prog, gs: Gifts(~limits, p, d), +r: Fl.Step, +x: R.Cx, +h: Lv.Right(~limits, r, p, x)) -> Nl.Live(False{}, d, Bls(p), r):
  match d gs:
    case 0n _:
      +n => e => never(~limits, p, r, x, h, n, e)
    case 1n+(+m) Tuple{gift, rest}:
      +a => q => ask.live(~limits, a, m, p, r, x, h, q, gift, +r2 => +x2 => +h2 => live(~limits, m, p, rest, r2, x2, h2))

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

def step.ask(a: Nl.Ask, +d: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, +z: {is_push(Fl.Step.next{s}) == False{} : Bool}, q: Nl.Asks(False{}, bs, Fl.Step.next{s}, a), l: Nl.Live(False{}, 1n+d, bs, Fl.State.step(bs, s))) ->
  Nl.Says(False{}, a) & Sigma<Fl.Val, y => Nl.Live(False{}, d, bs, Fl.Step.ret(bs, y, Nl.Ask.frames(a)))>:
  match a:
    case Nl.Ask.wrong{0n}:
      next.wrong(Nl.Says(False{}, Nl.Ask.wrong{0n}) & Sigma<Fl.Val, y => Nl.Live(False{}, d, bs, Fl.Step.ret(bs, y, Nil{}))>, s, q)
    case Nl.Ask.wrong{1n+(+m)}:
      l(Nl.Ask.wrong{m})(q)
    case Nl.Ask.push{0n, +g, +as, +c, +e, +vs, +fs}:
      (q1, _) = q
      push.no(Nl.Says(False{}, Nl.Ask.push{0n, g, as, c, e, vs, fs}) & Sigma<Fl.Val, y => Nl.Live(False{}, d, bs, Fl.Step.ret(bs, y, Con{Fl.Frame{g, vs}, fs}))>, Fl.Step.next{s}, g, as, c, e, fs, z, q1)
    case Nl.Ask.push{1n+(+m), +g, +as, +c, +e, +vs, +fs}:
      l(Nl.Ask.push{m, g, as, c, e, vs, fs})(q)
    case Nl.Ask.back{+n, +g, +as, +c, +e, +vs, +fs, +hs, +m, +v}:
      (w, _) = q
      K.ff(Nl.Says(False{}, Nl.Ask.back{n, g, as, c, e, vs, fs, hs, m, v}) & Sigma<Fl.Val, y => Nl.Live(False{}, d, bs, Fl.Step.ret(bs, y, Con{Fl.Frame{g, vs}, fs}))>, w)

# a state that is no push is live when the step after it is
def step.live(d: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, +z: {is_push(Fl.Step.next{s}) == False{} : Bool}, l: Nl.Live(False{}, d, bs, Fl.State.step(bs, s))) -> Nl.Live(False{}, d, bs, Fl.Step.next{s}):
  match d:
    case 0n:
      +n => q => fails.no(Empty, n, bs, s, q, l)
    case 1n+(+m):
      +a => q => step.ask(a, m, bs, s, z, q, l)

# The turns
# ---------

def beside.live(~limits: Cfg.Limits, +d: Nat, +p: Fs.Prog, +k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), gs: Gifts(~limits, p, d), h: Ln.Beside(~limits, Fl.State.step(Bls(p), Fs.Turn.start(k, i)), p)) -> Nl.Live(False{}, d, Bls(p), Fl.Step.next{Fs.Turn.start(k, i)}):
  (+x, g) = h
  step.live(d, Bls(p), Fs.Turn.start(k, i), start.push(k, i), live(~limits, d, p, gs, Fl.State.step(Bls(p), Fs.Turn.start(k, i)), x, g))

def known.live(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +d: Nat, +k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), gs: Gifts(~limits, Pr.Book.prog(~limits, n, ds, hs), d),
  h: Tk.Known(ds, Pr.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), k)) -> Nl.Live(False{}, d, Bls(Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, i)}):
  (+js, (+u, (+w, +s))) = h
  beside.live(~limits, d, Pr.Book.prog(~limits, n, ds, hs), k, i, gs, Ln.first(~limits, n, ds, hs, ok, js, k, u, i, w, s))

# FACT live_gift.bend: gift, d times
def gifts(~limits: Cfg.Limits, +p: Fs.Prog, d: Nat) -> Gifts(~limits, p, d):
  match d:
    case 0n:
      Unit{}
    case 1n+(+m):
      (Lg.given(~limits, p), gifts(~limits, p, m))

def starts(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +q: Fs.Prog, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +eq: {q == Pr.Book.prog(~limits, n, ds, hs) : Fs.Prog}, +i: Tg.Bytes(), +rs: Tk.Bs()) -> Nl.Starts(False{}, Fs.Prog.blocks(q), i, rs):
  %Equal.sym(Fs.Prog, q, Pr.Book.prog(~limits, n, ds, hs), eq) : Nl.Starts(False{}, Fs.Prog.blocks(_), i, rs)
  +t => +m => +us => +asked => +k => +j => +at => +d => known.live(~limits, n, ds, hs, ok, d, k, j, gifts(~limits, Pr.Book.prog(~limits, n, ds, hs), d), Tk.known(~limits, n, ds, hs, ok, t, m, i, rs, us, asked, k, j, at))

# FACT: Turns.live without the kinds
def turns(~limits: Cfg.Limits) -> Nl.Turns.live(~limits, False{}):
  +n => +ds => +hs => +q => +p => +read => +ok => +eq => +apart => +fine => +i => +rs => starts(~limits, n, ds, hs, q, ok, eq, i, rs)

# With the limits of the targets, so that the solver sees them
# ------------------------------------------------------------

def wasm.turns() -> Nl.Turns.live(~Tune.limits(), False{}):
  turns(~Tune.limits())

def spirv.turns() -> Nl.Turns.live(~Tus.limits(), False{}):
  turns(~Tus.limits())

# FACT: Never.law of steps.bend, with no premise
def wasm.never() -> Sp.Never.law(~Tune.limits()):
  Nl.wasm.never.law(wasm.turns())

def spirv.never() -> Sp.Never.law(~Tus.limits()):
  Nl.spirv.never.law(spirv.turns())
