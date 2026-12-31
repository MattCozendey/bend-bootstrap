# The value of a helper, seen in the blocks of the source program
# ================================================================
#
# A helper runs what Select compiles (New of join_spec.bend), with the cuts and the hook. c, e: the start of a call beside in the source program. The
# helper comes from there to its hook with the value y. FACT gives: then the call gives y in the source program, when it is not wrong on some frames.
#
# Two runs that end in the same way (value_joined.bend) do not say it for a hook that is stuck. So the value goes to the frame T of the runtime, which
# is in all programs, and from there to a hook that shows it (value_show.bend), in the source program with this hook as one more home.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./cut_names.bend as Cn
import ./cut_ok.bend as Ck
import ./home_found.bend as Hf
import ./more_run.bend as M
import ./value_flow.bend as V
import ./value_joined.bend as Vj
import ./value_show.bend as Sh

def Pts() -> Data:
  List<&2, Fs.Part>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# The program with a hook that shows
# ----------------------------------

def Own() -> Pts():
  Ck.Own(Nil{}, [Sh.Show()])

def Shown(+st: M.Bs(), +ps: Pts()) -> Fs.Prog:
  Fs.Prog{st, Ck.And(ps, Own())}

def shown.ok(+st: M.Bs(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), a: Cn.All.apart(ps, Cu.Home.cuts()) & Cn.All.apart(ps, Cu.Home.hook())) -> T(Fs.Prog.is_ok(Shown(st, ps))):
  (a1, a2) = a
  Ck.more.of(st, ps, Nil{}, [Sh.Show()], ok, Ck.named.more(ps, Nil{}, [Sh.Show()], {==}, {==}, Jb.ok.parts(st, ps, Ck.Raw(st, ps), ok), a1, a2), {==}, {==})

def raw.is(+st: M.Bs(), +ps: Pts()) -> {Js.Raw(Shown(st, ps)) == M.More(Js.Raw(Fs.Prog{st, ps}), [Sh.Show()]) : M.Bs()}:
  Ck.raw.more(st, ps, Own())

def raw.shows(+st: M.Bs(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Shown(st, ps)))) -> Sh.Shows(Js.Raw(Shown(st, ps))):
  K.p2.fst(Hf.Found(Js.Raw(Shown(st, ps)), Sh.Show()), Unit, Hf.home.found(Shown(st, ps), ok, Cu.Home.hook(), [Sh.Show()], Hf.among.r(ps, Own(), Cu.Home.hook(), [Sh.Show()], Inr{Inl{({==}, {==})}})))

def join.app(~limits: Cfg.Limits, ps: Pts(), +qs: Pts()) -> {Js.Parts.join(~limits, Ck.And(ps, qs)) == Ck.And(Js.Parts.join(~limits, ps), Js.Parts.join(~limits, qs)) : Pts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Equal.cong(Pts(), Pts(), x => Con{Fs.Part{h, Sl.Home.recode(Sl.Home.joined(~limits, bs))}, x}, Js.Parts.join(~limits, Ck.And(rest, qs)), Ck.And(Js.Parts.join(~limits, rest), Js.Parts.join(~limits, qs)), join.app(~limits, rest, qs))

# the blocks that the compiled program has more
def Extra(~limits: Cfg.Limits) -> M.Bs():
  Fs.Parts.blocks(Js.Parts.join(~limits, Own()))

def new.is(~limits: Cfg.Limits, +st: M.Bs(), +ps: Pts()) -> {Js.New(~limits, Shown(st, ps)) == M.More(Js.New(~limits, Fs.Prog{st, ps}), Extra(~limits)) : M.Bs()}:
  +s2 = {Sl.Home.recode(Sl.Home.joined(~limits, st)) : M.Bs()}
  %Equal.sym(Pts(), Js.Parts.join(~limits, Ck.And(ps, Own())), Ck.And(Js.Parts.join(~limits, ps), Js.Parts.join(~limits, Own())), join.app(~limits, ps, Own())) : {Ck.Raw(s2, _) == M.More(Js.New(~limits, Fs.Prog{st, ps}), Extra(~limits)) : M.Bs()}
  Ck.raw.more(s2, Js.Parts.join(~limits, ps), Js.Parts.join(~limits, Own()))

# How the call ends
# -----------------

def At(+c: Fl.Code, +e: Fl.Val, +g: Fl.Frame) -> Fl.Step:
  Wa.St(c, e, [g])

def TT(+y: Fl.Val) -> Fl.Step:
  V.At(V.T.code(), V.T.rest(), y)

# in the source program the call is wrong over T or over the hook, or it comes to the hook that shows y
def Ended(+bs: M.Bs(), +sh: M.Bs(), +c: Fl.Code, +e: Fl.Val, +y: Fl.Val) -> Data:
  Gc.Alt(Vj.Wrong(bs, At(c, e, V.T())), Gc.Alt(Vj.Wrong(sh, At(c, e, Sh.Hook())), Vj.Ended(sh, At(c, e, Sh.Hook()), Sh.End(y))))

# the frame g of the program cs gives its value to the frame t
def Back(+cs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +t: Fl.Frame, +y: Fl.Val) -> Data:
  A.Ex(Nat, i => V.Eq(Fl.State.run(i, cs, At(c, e, t)), Fl.Step.ret(cs, y, [t])))

def back(+cs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +g: Fl.Frame, +c0: Fl.Code, +v0: Fl.Val, +t: Fl.Frame, +y: Fl.Val, en: V.Ends(cs, g, c0, v0), st: V.Stops(cs, c0, v0), +n: Nat, h: V.Eq(Fl.State.run(n, cs, At(c, e, g)), V.At(c0, v0, y))) ->
  Back(cs, c, e, t, y):
  V.back.other(V.Way(cs, n, c, e, hs, q), V.Count(cs, n, c, e, hs, q), n, cs, c, e, g, c0, v0, t, y, en, st, V.kind.after(cs, n, c, e, hs, q), V.kind.at(cs, n, c, e, hs, q, g, Nil{}), V.kind.at(cs, n, c, e, hs, q, t, Nil{}), h)

def to.t.of(+bs: M.Bs(), +ms: M.Bs(), +ha: V.Has.app(bs), +c: Fl.Code, +e: Fl.Val, +y: Fl.Val, h: Back(M.More(bs, ms), c, e, V.T(), y)) -> Vj.Ended(M.More(bs, ms), At(c, e, V.T()), TT(y)):
  (+i, g) = h
  (i, Equal.trans(Fl.Step, Fl.State.run(i, M.More(bs, ms), At(c, e, V.T())), Fl.Step.ret(M.More(bs, ms), y, [V.T()]), TT(y), g, V.t.ends(M.More(bs, ms), V.app.more(bs, ms, ha))(y)))

# the helper gives y to T
def to.t(+bs: M.Bs(), +ms: M.Bs(), +ha: V.Has.app(bs), +hk: V.Has.hook(M.More(bs, ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +y: Fl.Val, h: Vj.Ended(M.More(bs, ms), At(c, e, V.Hook()), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y))) ->
  Vj.Ended(M.More(bs, ms), At(c, e, V.T()), TT(y)):
  (+n, g) = h
  to.t.of(bs, ms, ha, c, e, y, back(M.More(bs, ms), c, e, hs, q, V.Hook(), Fl.Code.stuck{}, Fl.Val.nil{}, V.T(), y, V.hook.ends(M.More(bs, ms), hk), V.hook.stops(M.More(bs, ms)), n, g))

def is.wrong(s: Fl.Step, +q: {M.Step.is_wrong(s) == True{} : Bool}) -> V.Eq(s, Fl.Step.wrong{}):
  match s:
    case Fl.Step.wrong{}:
      {==}
    case Fl.Step.next{+t}:
      K.ff(V.Eq(Fl.Step.next{t}, Fl.Step.wrong{}), q)
    case Fl.Step.done{+v}:
      K.ff(V.Eq(Fl.Step.done{v}, Fl.Step.wrong{}), q)
    case Fl.Step.stuck{}:
      K.ff(V.Eq(Fl.Step.stuck{}, Fl.Step.wrong{}), q)

# the helper has more blocks than New. So New does the same, or it is wrong
def less.if(w: Bool, +n: Nat, +bs: M.Bs(), +ms: M.Bs(), +s: Fl.Step, +t: Fl.Step, +q: {M.Step.is_wrong(Fl.State.run(n, bs, s)) == w : Bool}, +h: V.Eq(Fl.State.run(n, M.More(bs, ms), s), t)) -> Vj.Else(bs, s, bs, s, t):
  match w:
    case True{}:
      Inl{(n, is.wrong(Fl.State.run(n, bs, s), q))}
    case False{}:
      Inr{(n, Equal.trans(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(n, M.More(bs, ms), s), t, V.same.run(n, bs, ms, s, q), h))}

def less(+bs: M.Bs(), +ms: M.Bs(), +s: Fl.Step, +t: Fl.Step, h: Vj.Ended(M.More(bs, ms), s, t)) -> Vj.Else(bs, s, bs, s, t):
  (+n, g) = h
  less.if(M.Step.is_wrong(Fl.State.run(n, bs, s)), n, bs, ms, s, t, {==}, g)

# New with the hook that shows comes from T to this hook
def to.hook(+bs: M.Bs(), +ms: M.Bs(), +ha: V.Has.app(bs), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +y: Fl.Val, h: Vj.Ended(bs, At(c, e, V.T()), TT(y))) -> Back(M.More(bs, ms), c, e, Sh.Hook(), y):
  (+n, g) = h
  back(M.More(bs, ms), c, e, hs, q, V.T(), V.T.code(), V.T.rest(), Sh.Hook(), y, V.t.ends(M.More(bs, ms), V.app.more(bs, ms, ha)), V.t.stops(M.More(bs, ms)), n, V.to.more(n, bs, ms, At(c, e, V.T()), TT(y), g, {==}))

def goes.on(+cs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +y: Fl.Val, h: Back(cs, c, e, Sh.Hook(), y), g: Vj.Ended(cs, Fl.Step.ret(cs, y, [Sh.Hook()]), Sh.End(y))) -> Vj.Ended(cs, At(c, e, Sh.Hook()), Sh.End(y)):
  (+i, a) = h
  (+j, b) = g
  (Nat.add(i, j), Sh.run.then(i, j, cs, At(c, e, Sh.Hook()), Fl.Step.ret(cs, y, [Sh.Hook()]), Sh.End(y), a, b))

def new.shows(~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +sh: Sh.Shows(Js.Raw(p)), +y: Fl.Val) -> Vj.Ended(Js.New(~limits, p), Fl.Step.ret(Js.New(~limits, p), y, [Sh.Hook()]), Sh.End(y)):
  Vj.raw.new(~limits, p, Fl.Step.ret(Js.Raw(p), y, [Sh.Hook()]), Fl.Step.ret(Js.Mid(~limits, p), y, [Sh.Hook()]), Fl.Step.ret(Js.New(~limits, p), y, [Sh.Hook()]), Sh.End(y), {==}, {==}, Vj.same.ret(~limits, p, ok, y, [Sh.Hook()]), (2n, Sh.show.end(Js.Raw(p), sh, y)))

def shown(~limits: Cfg.Limits, +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +sh: Sh.Shows(Js.Raw(p)), +c: Fl.Code, +e: Fl.Val, +y: Fl.Val, h: Back(Js.New(~limits, p), c, e, Sh.Hook(), y)) -> Vj.Else(Js.Raw(p), At(c, e, Sh.Hook()), Js.Raw(p), At(c, e, Sh.Hook()), Sh.End(y)):
  Vj.new.raw(~limits, p, At(c, e, Sh.Hook()), At(c, e, Sh.Hook()), At(c, e, Sh.Hook()), Sh.End(y), {==}, Vj.same.at(~limits, p, ok, At(c, e, Sh.Hook())), goes.on(Js.New(~limits, p), c, e, y, h, new.shows(~limits, p, ok, sh, y)))

def ended.of(+bs: M.Bs(), +sh: M.Bs(), +c: Fl.Code, +e: Fl.Val, +y: Fl.Val, h: Vj.Else(sh, At(c, e, Sh.Hook()), sh, At(c, e, Sh.Hook()), Sh.End(y))) -> Ended(bs, sh, c, e, y):
  match h:
    case Inl{w}:
      Inr{Inl{w}}
    case Inr{g}:
      Inr{Inr{g}}

def both.wrong(+bs: M.Bs(), +s: Fl.Step, h: Vj.Else(bs, s, bs, s, Fl.Step.wrong{})) -> Vj.Wrong(bs, s):
  match h:
    case Inl{w}:
      w
    case Inr{w}:
      w

def ended.if(~limits: Cfg.Limits, +st: M.Bs(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ok2: T(Fs.Prog.is_ok(Shown(st, ps))), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +y: Fl.Val,
  h: Vj.Else(Js.New(~limits, Fs.Prog{st, ps}), At(c, e, V.T()), Js.New(~limits, Fs.Prog{st, ps}), At(c, e, V.T()), TT(y))) -> Ended(Js.Raw(Fs.Prog{st, ps}), Js.Raw(Shown(st, ps)), c, e, y):
  match h:
    case Inl{w}:
      +p = {Fs.Prog{st, ps} : Fs.Prog}
      Inl{both.wrong(Js.Raw(p), At(c, e, V.T()), Vj.new.raw(~limits, p, At(c, e, V.T()), At(c, e, V.T()), At(c, e, V.T()), Fl.Step.wrong{}, {==}, Vj.same.at(~limits, p, ok, At(c, e, V.T())), w))}
    case Inr{g}:
      +p = {Fs.Prog{st, ps} : Fs.Prog}
      ended.of(Js.Raw(p), Js.Raw(Shown(st, ps)), c, e, y, shown(~limits, Shown(st, ps), ok2, raw.shows(st, ps, ok2), c, e, y,
        (%Equal.sym(M.Bs(), Js.New(~limits, Shown(st, ps)), M.More(Js.New(~limits, p), Extra(~limits)), new.is(~limits, st, ps)) : Back(_, c, e, Sh.Hook(), y); to.hook(Js.New(~limits, p), Extra(~limits), {==}, c, e, hs, q, y, g))))

# FACT: a helper with the blocks ms more comes to its hook with y
def ended(~limits: Cfg.Limits, +st: M.Bs(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ok2: T(Fs.Prog.is_ok(Shown(st, ps))), +ms: M.Bs(), +hk: V.Has.hook(M.More(Js.New(~limits, Fs.Prog{st, ps}), ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +y: Fl.Val,
  h: Vj.Ended(M.More(Js.New(~limits, Fs.Prog{st, ps}), ms), At(c, e, V.Hook()), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y))) -> Ended(Js.Raw(Fs.Prog{st, ps}), Js.Raw(Shown(st, ps)), c, e, y):
  ended.if(~limits, st, ps, ok, ok2, c, e, hs, q, y, less(Js.New(~limits, Fs.Prog{st, ps}), ms, At(c, e, V.T()), TT(y), to.t(Js.New(~limits, Fs.Prog{st, ps}), ms, {==}, hk, c, e, hs, q, y, h)))

# The value
# ---------

def t.fine(+bs: M.Bs(), +ha: V.Has.app(bs), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: V.Safe(bs, c, e, f, fs), +n: Nat) -> V.Fine(Fl.State.run(n, bs, At(c, e, V.T()))):
  V.stage.fine(V.Way(bs, n, c, e, hs, q), V.Count(bs, n, c, e, hs, q), n, bs, c, e, f, fs, V.T(), V.T.code(), V.T.rest(), V.t.ends(bs, ha), V.t.stops(bs), V.kind.after(bs, n, c, e, hs, q), V.kind.at(bs, n, c, e, hs, q, V.T(), Nil{}), V.kind.at(bs, n, c, e, hs, q, f, fs), s(V.Count(bs, n, c, e, hs, q)))

# FACT: then the call gives y, when it is not wrong on the frames f and fs
def gives(+bs: M.Bs(), +ha: V.Has.app(bs), +sh: Sh.Shows(M.More(bs, [Sh.Show()])), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +y: Fl.Val, h: Ended(bs, M.More(bs, [Sh.Show()]), c, e, y), +f: Fl.Frame, +fs: Ac.Fs(), s: V.Safe(bs, c, e, f, fs)) -> V.Gives(bs, c, e, y):
  match h:
    case Inl{Tuple{+n, w}}:
      V.not.wrong(V.Gives(bs, c, e, y), Fl.State.run(n, bs, At(c, e, V.T())), w, t.fine(bs, ha, c, e, hs, q, f, fs, s, n))
    case Inr{Inl{Tuple{+n, w}}}:
      V.not.wrong(V.Gives(bs, c, e, y), Fl.State.run(n, M.More(bs, [Sh.Show()]), At(c, e, Sh.Hook())), w, Sh.fine(bs, [Sh.Show()], sh, c, e, hs, q, f, fs, s, n))
    case Inr{Inr{Tuple{+n, +w}}}:
      Sh.gives(bs, [Sh.Show()], ha, sh, c, e, hs, q, f, fs, s, n, y, w)

# with the limits of a target, so that the solver sees it
def wasm.ended(+st: M.Bs(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ok2: T(Fs.Prog.is_ok(Shown(st, ps))), +ms: M.Bs(), +hk: V.Has.hook(M.More(Js.New(~Tune.limits(), Fs.Prog{st, ps}), ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +y: Fl.Val,
  h: Vj.Ended(M.More(Js.New(~Tune.limits(), Fs.Prog{st, ps}), ms), At(c, e, V.Hook()), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y))) -> Ended(Js.Raw(Fs.Prog{st, ps}), Js.Raw(Shown(st, ps)), c, e, y):
  ended(~Tune.limits(), st, ps, ok, ok2, ms, hk, c, e, hs, q, y, h)
