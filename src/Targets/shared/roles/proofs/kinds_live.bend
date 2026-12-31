# The kinds of the values of a run
# ================================
#
# Kinds.law of steps.bend, from the induction of never_live.bend with kd: a frame that a right run pushes has terms and lists of terms, and a term comes
# back from a call beside. FACT frame: so are the levels of each place that are no holes. FACT value: so what a helper gives to its hook is a term.
# FACT kinds.law: Kinds.law from Turns.live.

import Base
import ../../target.bend as Tg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Lf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Program/impl.bend as Pg
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./cut_found.bend as F
import ./cut_names.bend as Cn
import ./cut_ok.bend as Ck
import ./cut_quiet.bend as Q
import ./cut_real.bend as Cr
import ./helper_ends.bend as He
import ./home_found.bend as Hf
import ./hook_source.bend as Hs
import ./more_run.bend as M
import ./never.bend as Nv
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./valid_hook.bend as Vh
import ./value_flow.bend as V
import ./value_helper.bend as H
import ./value_joined.bend as Vj
import ./value_show.bend as Sh
import ./helper_answer.bend as Ha
import ./cut_sticks.bend as Cy
import ./stick_same.bend as Sk
import ./stick_term.bend as St
import ../../../Pair/proofs/partner.bend as Pp
import ../../../../Compiler/Native/proofs/terms.bend as Te

import ./never_end.bend as Ne
import ./never_held.bend as Nh
import ./never_live.bend as Nl
import ./turns_live.bend as Tl
import ./kinds_left.bend as Kl
import ./steps.bend as Sp
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../../Compiler/Native/proofs/one.bend as Oc
import ../../../Spirv/tuning.bend as Tuns

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MB() -> Data:
  Maybe<&2, Nc.Beside>

def MV() -> Data:
  Maybe<&2, Fl.Val>

def Bs() -> Data:
  List<&2, Tg.Bytes()>

# The levels that are no holes
# ----------------------------

def drop(d: Nat, v: Fl.Val) -> Fl.Val:
  match d v:
    case 0n v0:
      v0
    case 1n+p Fl.Val.con{_, rest}:
      drop(p, rest)
    case 1n+p _:
      Fl.Val.nil{}

def tail(v: Fl.Val) -> Fl.Val:
  match v:
    case Fl.Val.con{_, rest}:
      rest
    case _:
      Fl.Val.nil{}

def head(v: Fl.Val) -> MV():
  match v:
    case Fl.Val.con{x, _}:
      Some{x}
    case _:
      None{}

def drop.nil(d: Nat) -> {drop(d, Fl.Val.nil{}) == Fl.Val.nil{} : Fl.Val}:
  match d:
    case 0n:
      {==}
    case 1n+_:
      {==}

def drop.next(d: Nat, v: Fl.Val) -> {drop(1n+d, v) == tail(drop(d, v)) : Fl.Val}:
  match d v:
    case 0n Fl.Val.con{+x, +rest}:
      {==}
    case 0n Fl.Val.lab{+x1}:
      {==}
    case 0n Fl.Val.rfl{}:
      {==}
    case 0n Fl.Val.opq{}:
      {==}
    case 0n Fl.Val.tup{+x1, +x2, +x3}:
      {==}
    case 0n Fl.Val.ctor{+x1, +x2}:
      {==}
    case 0n Fl.Val.nat{+x1}:
      {==}
    case 0n Fl.Val.u32{+x1}:
      {==}
    case 0n Fl.Val.word{+x1, +x2}:
      {==}
    case 0n Fl.Val.odd{+x1}:
      {==}
    case 0n Fl.Val.fun{+x1, +x2}:
      {==}
    case 0n Fl.Val.exp{+x1, +x2}:
      {==}
    case 0n Fl.Val.nil{}:
      {==}
    case 1n+(+p) Fl.Val.con{+x, +rest}:
      drop.next(p, rest)
    case 1n+(+p) Fl.Val.lab{+x1}:
      {==}
    case 1n+(+p) Fl.Val.rfl{}:
      {==}
    case 1n+(+p) Fl.Val.opq{}:
      {==}
    case 1n+(+p) Fl.Val.tup{+x1, +x2, +x3}:
      {==}
    case 1n+(+p) Fl.Val.ctor{+x1, +x2}:
      {==}
    case 1n+(+p) Fl.Val.nat{+x1}:
      {==}
    case 1n+(+p) Fl.Val.u32{+x1}:
      {==}
    case 1n+(+p) Fl.Val.word{+x1, +x2}:
      {==}
    case 1n+(+p) Fl.Val.odd{+x1}:
      {==}
    case 1n+(+p) Fl.Val.fun{+x1, +x2}:
      {==}
    case 1n+(+p) Fl.Val.exp{+x1, +x2}:
      {==}
    case 1n+(+p) Fl.Val.nil{}:
      {==}

def drop.head(d: Nat, v: Fl.Val) -> {Fl.Val.at(v, d) == head(drop(d, v)) : MV()}:
  match d v:
    case 0n Fl.Val.con{+x, +rest}:
      {==}
    case 0n Fl.Val.lab{+x1}:
      {==}
    case 0n Fl.Val.rfl{}:
      {==}
    case 0n Fl.Val.opq{}:
      {==}
    case 0n Fl.Val.tup{+x1, +x2, +x3}:
      {==}
    case 0n Fl.Val.ctor{+x1, +x2}:
      {==}
    case 0n Fl.Val.nat{+x1}:
      {==}
    case 0n Fl.Val.u32{+x1}:
      {==}
    case 0n Fl.Val.word{+x1, +x2}:
      {==}
    case 0n Fl.Val.odd{+x1}:
      {==}
    case 0n Fl.Val.fun{+x1, +x2}:
      {==}
    case 0n Fl.Val.exp{+x1, +x2}:
      {==}
    case 0n Fl.Val.nil{}:
      {==}
    case 1n+(+p) Fl.Val.con{+x, +rest}:
      drop.head(p, rest)
    case 1n+(+p) Fl.Val.lab{+x1}:
      {==}
    case 1n+(+p) Fl.Val.rfl{}:
      {==}
    case 1n+(+p) Fl.Val.opq{}:
      {==}
    case 1n+(+p) Fl.Val.tup{+x1, +x2, +x3}:
      {==}
    case 1n+(+p) Fl.Val.ctor{+x1, +x2}:
      {==}
    case 1n+(+p) Fl.Val.nat{+x1}:
      {==}
    case 1n+(+p) Fl.Val.u32{+x1}:
      {==}
    case 1n+(+p) Fl.Val.word{+x1, +x2}:
      {==}
    case 1n+(+p) Fl.Val.odd{+x1}:
      {==}
    case 1n+(+p) Fl.Val.fun{+x1, +x2}:
      {==}
    case 1n+(+p) Fl.Val.exp{+x1, +x2}:
      {==}
    case 1n+(+p) Fl.Val.nil{}:
      {==}

def next.of(+d: Nat, +V: Fl.Val, +v: Fl.Val, e: {drop(d, V) == v : Fl.Val}) -> {drop(1n+d, V) == tail(v) : Fl.Val}:
  %e : {drop(1n+d, V) == tail(_) : Fl.Val}
  drop.next(d, V)

def at.of(+d: Nat, +V: Fl.Val, +v: Fl.Val, e: {drop(d, V) == v : Fl.Val}) -> {Fl.Val.at(V, d) == head(v) : MV()}:
  %e : {Fl.Val.at(V, d) == head(_) : MV()}
  drop.head(d, V)

def heads(+gs: Nc.Holes(), +V: Fl.Val, +W: Fl.Val, +s: A.Same(gs, V, W), +d: Nat, +v: Fl.Val, +w: Fl.Val, ev: {drop(d, V) == v : Fl.Val}, ew: {drop(d, W) == w : Fl.Val}, h: {Nc.Holes.has(gs, d) == False{} : Bool}) -> {head(v) == head(w) : MV()}:
  K.trans3(MV(), head(v), Fl.Val.at(V, d), Fl.Val.at(W, d), head(w), Equal.sym(MV(), Fl.Val.at(V, d), head(v), at.of(d, V, v, ev)), A.same.at(gs, V, W, d, s, h), at.of(d, W, w, ew))

# b: the level is a hole
def one.con(b: Bool, +x: Fl.Val, +y: Fl.Val, k: T(Kl.Kinded(y)), h: {b == False{} : Bool} -> {Some{x} == Some{y} : MV()}) -> T(Kl.Kinded(Bool.pick(Fl.Val, b, Fl.Val.opq{}, x))):
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Fl.Val, x, y, K.some.inj(Fl.Val, x, y, h({==}))) : T(Kl.Kinded(_))
      k

def one.nil(b: Bool, +x: Fl.Val, h: {b == False{} : Bool} -> {Some{x} == None{} : MV()}) -> T(Kl.Kinded(Bool.pick(Fl.Val, b, Fl.Val.opq{}, x))):
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Fl.Val, T(Kl.Kinded(x)), x, Equal.sym(MV(), Some{x}, None{}, h({==})))

# the levels vs of V from d on, and those of W that have kinds
def levels(vs: Fl.Val, ws: Fl.Val, +gs: Nc.Holes(), +V: Fl.Val, +W: Fl.Val, +s: A.Same(gs, V, W), +d: Nat, +ev: {drop(d, V) == vs : Fl.Val}, +ew: {drop(d, W) == ws : Fl.Val}, +k: T(Sa.Levels.are_kinds(ws))) -> Kl.Left(vs, gs, d):
  match vs ws:
    case Fl.Val.con{+x, +rest} Fl.Val.con{+y, +more}:
      K.and.i(Kl.Kinded(Bool.pick(Fl.Val, Nc.Holes.has(gs, d), Fl.Val.opq{}, x)), Sa.Levels.are_kinds(Ro.Values.left(rest, gs, 1n+d)),
        one.con(Nc.Holes.has(gs, d), x, y, K.and.l(Kl.Kinded(y), Sa.Levels.are_kinds(more), k), h => heads(gs, V, W, s, d, Fl.Val.con{x, rest}, Fl.Val.con{y, more}, ev, ew, h)),
        levels(rest, more, gs, V, W, s, 1n+d, next.of(d, V, Fl.Val.con{x, rest}, ev), next.of(d, W, Fl.Val.con{y, more}, ew), K.and.r(Kl.Kinded(y), Sa.Levels.are_kinds(more), k)))
    case Fl.Val.con{+x, +rest} Fl.Val.nil{}:
      K.and.i(Kl.Kinded(Bool.pick(Fl.Val, Nc.Holes.has(gs, d), Fl.Val.opq{}, x)), Sa.Levels.are_kinds(Ro.Values.left(rest, gs, 1n+d)),
        one.nil(Nc.Holes.has(gs, d), x, h => heads(gs, V, W, s, d, Fl.Val.con{x, rest}, Fl.Val.nil{}, ev, ew, h)),
        levels(rest, Fl.Val.nil{}, gs, V, W, s, 1n+d, next.of(d, V, Fl.Val.con{x, rest}, ev), next.of(d, W, Fl.Val.nil{}, ew), {==}))
    case Fl.Val.con{+x, +rest} Fl.Val.lab{+y1}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.rfl{}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.opq{}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.tup{+y1, +y2, +y3}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.ctor{+y1, +y2}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.nat{+y1}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.u32{+y1}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.word{+y1, +y2}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.odd{+y1}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.fun{+y1, +y2}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.con{+x, +rest} Fl.Val.exp{+y1, +y2}:
      K.ff(Kl.Left(Fl.Val.con{x, rest}, gs, d), k)
    case Fl.Val.lab{+x1} +w:
      {==}
    case Fl.Val.rfl{} +w:
      {==}
    case Fl.Val.opq{} +w:
      {==}
    case Fl.Val.tup{+x1, +x2, +x3} +w:
      {==}
    case Fl.Val.ctor{+x1, +x2} +w:
      {==}
    case Fl.Val.nat{+x1} +w:
      {==}
    case Fl.Val.u32{+x1} +w:
      {==}
    case Fl.Val.word{+x1, +x2} +w:
      {==}
    case Fl.Val.odd{+x1} +w:
      {==}
    case Fl.Val.fun{+x1, +x2} +w:
      {==}
    case Fl.Val.exp{+x1, +x2} +w:
      {==}
    case Fl.Val.nil{} +w:
      {==}

def held.frame(+bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), h: Nl.Held(True{}, 0n, bs, Pa.Place{Fl.Frame{f, vs}, gs})) -> Kl.Left(vs, gs, 1n):
  (+y, h1) = h
  (+ws, h2) = h1
  (+fs, h3) = h2
  (h4, _) = h3
  (+s, +k) = h4
  levels(vs, ws, gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}, s, 1n, {==}, {==}, k)

# FACT: each place of the run
def frame(+bs: M.Bs(), +ha: V.Has.app(bs), +i: Tg.Bytes(), +rs: Bs(), h: Nl.Starts(True{}, bs, i, rs), +path: Pa.Path, +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +e: {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>}) -> Kl.Left(vs, gs, 1n):
  held.frame(bs, f, vs, gs, Nl.path(path, True{}, 0n, bs, ha, i, rs, Pa.Place{Fl.Frame{f, vs}, gs}, e, h))

# The call beside makes a call at its end
# ---------------------------------------

def Calls(b: Nc.Beside) -> Data:
  match b:
    case Nc.Beside{+c, +e, +hs, _, _, _}:
      T(Nc.Reads.is_beside(Nc.Code.scan(c, Fl.Val.length(e), hs, Nil{})))

def with.calls(ok: Bool, m: A.MV(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +b: Nc.Beside, p: {Re.Is.b(d, e, hs) == ok : Bool},
  h: {Nc.Beside.with(ok, m, g, as, d, e, hs, js) == Some{b} : Wa.MB()}) -> Calls(b):
  match ok m:
    case True{} Some{+ws}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, e, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, b, h) : Calls(_)
      p
    case True{} None{}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case False{} Some{_}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case False{} None{}:
      K.none.some(Nc.Beside, Calls(b), b, h)

def here.calls(c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +b: Nc.Beside, h: {Nc.Beside.here(c, e, hs, js) == Some{b} : Wa.MB()}) -> Calls(b):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      with.calls(Re.Is.b(d, e, hs), Fl.Atom.vals(e, as), g, as, d, e, hs, js, b, {==}, h)
    case Fl.Code.op{_, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.open{_, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.split{_, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.unpair{_, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.pair{_, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.data{_, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.rfl{_, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.norm{_, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.more{_, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.len{_, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.ret{_}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.eval{_}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.app{_, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.jump{_, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.min{_, _}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case Fl.Code.stuck{}:
      K.none.some(Nc.Beside, Calls(b), b, h)

def or.calls(m: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> Wa.MB(), +b: Nc.Beside, f: {m == Some{b} : Wa.MB()} -> Calls(b), g: @+k: Nc.Holes() -> {more(k) == Some{b} : Wa.MB()} -> Calls(b),
  h: {Nc.Beside.or(m, hs, more) == Some{b} : Wa.MB()}) -> Calls(b):
  match m hs:
    case Some{+x} Some{_}:
      f(h)
    case Some{+x} None{}:
      f(h)
    case None{} Some{+k}:
      g(k, h)
    case None{} None{}:
      K.none.some(Nc.Beside, Calls(b), b, h)

def find.calls(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Nc.Holes(), +b: Nc.Beside, h: {Nc.Beside.find(k, bs, s, hs) == Some{b} : Wa.MB()}) -> Calls(b):
  match k s:
    case 0n _:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      or.calls(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs3), b,
        p => here.calls(c, e, hs, js, b, p), +hs3 => p => find.calls(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs3, b, p), h)
    case 1n+_ Fl.Step.done{_}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case 1n+_ Fl.Step.stuck{}:
      K.none.some(Nc.Beside, Calls(b), b, h)
    case 1n+_ Fl.Step.wrong{}:
      K.none.some(Nc.Beside, Calls(b), b, h)

# What comes back
# ---------------

def back.says(+bs: M.Bs(), +v: Fl.Val, +a: Nl.Ask, +e: {a == a : Nl.Ask}, h: T(Fl.Val.is_term(v)) & Sigma<Fl.Val, y => Nl.Live(True{}, 0n, bs, Fl.Step.ret(bs, y, Nl.Ask.frames(a)))>) -> T(Fl.Val.is_term(v)):
  (x, _) = h
  x

def back.ask(+bs: M.Bs(), +s: Fl.Step, l: Nl.Live(True{}, 1n, bs, s), +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Ac.Fs(), +hs: Nc.Holes(), +v: Fl.Val,
  +q: {Fl.State.run(n, bs, s) == Fl.Step.next{Fl.State{Fl.Code.push{g, as, c}, e, fs}} : Fl.Step}, +w: {Fl.Atom.vals(e, as) == Some{vs} : A.MV()}, +b: T(Nc.Reads.is_beside(Nc.Code.scan(c, Fl.Val.length(e), hs, Nil{}))),
  r: Sigma<Nat, m => {Fl.State.run(m, bs, Wa.St(c, e, Con{Fl.Frame{g, vs}, fs})) == Fl.Step.ret(bs, v, Con{Fl.Frame{g, vs}, fs}) : Fl.Step}>) -> T(Fl.Val.is_term(v)):
  (+m, +t) = r
  +a = {Nl.Ask.back{n, g, as, c, e, vs, fs, hs, m, v} : Nl.Ask}
  back.says(bs, v, a, {==}, l(a)(({==}, ((q, Equal.trans(Fl.Step, Fl.State.run(1n+n, bs, s), Fl.State.step(bs, Fl.State{Fl.Code.push{g, as, c}, e, fs}), Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, vs}, fs}}},
    P.next.run(n, bs, s, Fl.Code.push{g, as, c}, e, fs, q), Re.push.on(bs, g, as, c, e, vs, fs, w))), (b, t)))))

# b gives v, and r is the same call in the run
def back.call(+bs: M.Bs(), +s: Fl.Step, l: Nl.Live(True{}, 1n, bs, s), b: Nc.Beside, r: Nc.Beside, +fs: Ac.Fs(), +v: Fl.Val, +q: Cc.Free(b), k: Wa.Like(b, r), +y: Calls(r), h: Nl.Comes(bs, s, r, fs), g: Nc.Beside.gives(bs, b, v)) -> T(Fl.Val.is_term(v)):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g1, +vs}, +gs, +js} Nc.Beside{+c2, +u, +hs2, Fl.Frame{+g2, +ws}, +gs2, +js2}:
      (+ec, (_, (_, (_, (+a, _))))) = k
      (+j, (+as, (+p, +w))) = h
      +over = {List.append(&2, Fl.Frame, js2, fs) : Ac.Fs()}
      back.ask(bs, s, l, j, g2, as, c2, u, ws, over, hs2, v, p, w, y, (%ec : Sigma<Nat, m => {Fl.State.run(m, bs, Wa.St(_, u, Con{Fl.Frame{g2, ws}, over})) == Fl.Step.ret(bs, v, Con{Fl.Frame{g2, ws}, over}) : Fl.Step}>;
        Cc.gives.back(bs, c, e, u, hs, v, Fl.Frame{g2, ws}, over, q, a, g(Fl.Frame{g2, ws})(over))))

def back.comes(+k: Nat, +bs: M.Bs(), +hs: Nc.Holes(), +b: Nc.Beside, +q: Cc.Free(b), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +v: Fl.Val, h: Nc.Beside.comes(k, bs, hs, b, Fl.Frame{f, ws}, y), l: Nl.Live(True{}, 1n, bs, Nh.On(bs, f, ws, y, fs)), g: Nc.Beside.gives(bs, b, v)) -> T(Fl.Val.is_term(v)):
  (+r, h1) = h
  (+e, h2) = h1
  (k2, _) = h2
  back.call(bs, Nh.On(bs, f, ws, y, fs), l, b, r, fs, v, q, Hs.like.data(b, r, k2), find.calls(k, bs, Fl.Step.ret(bs, y, [Fl.Frame{f, ws}]), hs, r, e), Nl.comes.on(bs, f, ws, y, fs, r, Nl.reached(k, bs, Fl.Step.ret(bs, y, [Fl.Frame{f, ws}]), hs, r, e)), g)

def back.ends(+k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +t: Pa.Offer, +b: Nc.Beside, +q: Cc.Free(b), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +v: Fl.Val, h: Nh.Ends(k, bs, gs, t, b, f, ws, y), l: Nl.Live(True{}, 1n, bs, Nh.On(bs, f, ws, y, fs)), g: Nc.Beside.gives(bs, b, v)) -> T(Fl.Val.is_term(v)):
  match h:
    case Inl{x}:
      (_, w) = x
      Nl.fails(T(Fl.Val.is_term(v)), True{}, 0n, bs, Nh.On(bs, f, ws, y, fs), l, w(fs))
    case Inr{c}:
      back.comes(1n+k, bs, Pa.Offer.gaps(t), b, q, f, ws, y, fs, v, c, l, g)

def Given(+k: Nat, +bs: M.Bs(), +t: Pa.Offer, +v: Fl.Val) -> Type:
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : MB()} & Nc.Beside.gives(bs, b, v)>

# the call of the offer is safe, so what the helper gives it gives in the source program
def given(+k: Nat, +bs: M.Bs(), +t: Pa.Offer, +v: Fl.Val, c: Nh.Called(k, bs, t), a: Ha.Answer(k, bs, t, v)) -> Given(k, bs, t, v):
  (+b, c1) = c
  (+e, s) = c1
  (+b2, a1) = a
  (+e2, a2) = a1
  (b, (e, Nh.safe.gives(bs, b, v, s, (%Hs.same.beside(Pa.Offer.beside(k, bs, t), b, b2, e, e2) : @+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, _, f, fs) -> Nc.Beside.gives(bs, _, v); a2))))

def value.both(+k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +t: Pa.Offer, +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +v: Fl.Val, h: Nh.Known(k, bs, gs, t, f, ws, y), l: Nl.Live(True{}, 1n, bs, Nh.On(bs, f, ws, y, fs)), g: Given(k, bs, t, v)) -> T(Fl.Val.is_term(v)):
  (+b, h1) = h
  (+e, o) = h1
  (+b2, g1) = g
  (+e2, g2) = g1
  back.ends(k, bs, gs, t, b, Ha.free.of(k, bs, t, b, e), f, ws, y, fs, v, o, l, (%Hs.same.beside(Pa.Offer.beside(k, bs, t), b, b2, e, e2) : Nc.Beside.gives(bs, _, v); g2))

def value.held(+k: Nat, +bs: M.Bs(), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +t: Pa.Offer, +pl: {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>},
  +of: {Pa.Place.offer(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}) == Some{t} : Maybe<&2, Pa.Offer>}, +v: Fl.Val, h: Nl.Held(True{}, 1n, bs, Pa.Place{Fl.Frame{f, vs}, gs}), g: Given(k, bs, t, v)) -> T(Fl.Val.is_term(v)):
  (+y, h1) = h
  (+ws, h2) = h1
  (+fs, h3) = h2
  (h4, l) = h3
  (+s, _) = h4
  value.both(k, bs, gs, t, f, ws, y, fs, v, Nh.known(k, bs, path, i, rs, f, vs, gs, t, pl, of, ws, y, A.alike.of(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}, s)), l, g)

def value.place(p: Maybe<&2, Pa.Place>, +bs: M.Bs(), +ha: V.Has.app(bs), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +k: Nat, +t: Pa.Offer, +pl: {Pa.Path.fork(bs, path, i, rs) == p : Maybe<&2, Pa.Place>},
  +of: {Maybe.bind(&2, Pa.Place, Pa.Offer, p, x => Pa.Place.offer(k, bs, x)) == Some{t} : Maybe<&2, Pa.Offer>}, +v: Fl.Val, h: Nl.Starts(True{}, bs, i, rs), g: Given(k, bs, t, v)) -> T(Fl.Val.is_term(v)):
  match p:
    case Some{Pa.Place{Fl.Frame{+f, +vs}, +gs}}:
      value.held(k, bs, path, i, rs, f, vs, gs, t, pl, of, v, Nl.path(path, True{}, 1n, bs, ha, i, rs, Pa.Place{Fl.Frame{f, vs}, gs}, pl, h), g)
    case None{}:
      K.none.some(Pa.Offer, T(Fl.Val.is_term(v)), t, of)

# A frame that gets stuck gives nothing
# -------------------------------------

def Hooks(+cs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +v: Fl.Val) -> Data:
  A.Ex(Nat, m => V.Eq(Fl.State.run(m, cs, Wa.St(c, e, [V.Hook()])), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v)))

# over the frame that takes no value, the run would be wrong
def low.not(+cs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +v: Fl.Val, h: He.Back(cs, c, e, P.Low.frame(cs), v), s: A.Ex(Nat, n => V.Eq(Fl.State.run(n, cs, Wa.St(c, e, [P.Low.frame(cs)])), Fl.Step.stuck{}))) -> Empty:
  (+i, g) = h
  V.not.wrong(Empty, Fl.State.run(i, cs, Wa.St(c, e, [P.Low.frame(cs)])), Equal.trans(Fl.Step, Fl.State.run(i, cs, Wa.St(c, e, [P.Low.frame(cs)])), Fl.Step.ret(cs, v, [P.Low.frame(cs)]), Fl.Step.wrong{}, g, P.low.wrong(cs, v, Nil{})),
    Ne.stuck.fine(i, cs, Wa.St(c, e, [P.Low.frame(cs)]), s))

def stuck.not(+cs: M.Bs(), +hk: V.Has.hook(cs), +c: Fl.Code, +e: Fl.Val, +v: Fl.Val, h: Hooks(cs, c, e, v), s: A.Ex(Nat, n => V.Eq(Fl.State.run(n, cs, Wa.St(c, e, [P.Low.frame(cs)])), Fl.Step.stuck{}))) -> Empty:
  (+m, g) = h
  low.not(cs, c, e, v, He.back(cs, c, e, Nil{}, Oc.sees.nil(c), V.Hook(), Fl.Code.stuck{}, Fl.Val.nil{}, P.Low.frame(cs), v, V.hook.ends(cs, hk), V.hook.stops(cs), m, g), s)

def stuck.on(+bs: M.Bs(), +cs: M.Bs(), +hk: V.Has.hook(cs), +k: Nat, +vs: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +x: {Cu.Code.cut(c, n, [0n], Cu.End.call{}) == Some{c2} : Maybe<&2, Fl.Code>},
  +d2: {Fl.Block.find(cs, g) == Some{Fl.Block{g, Fl.Way.fun{False{}}, n, c2}} : Maybe<&2, Fl.Block>}, a: Ne.Entered(n, k, bs, c, vs, hs), +m: Nat, +v: Fl.Val, +t: V.Eq(Fl.State.run(m, cs, Ha.Start(cs, g, Ro.Values.left(vs, hs, 1n))), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v))) -> Empty:
  (+l, h) = a
  +us = {Ro.Values.left(vs, hs, 1n) : Fl.Val}
  +l2 = {Equal.trans(Nat, n, 1n+Fl.Val.length(vs), 1n+Fl.Val.length(us), l, Equal.cong(Nat, Nat, n0 => 1n+n0, Fl.Val.length(vs), Fl.Val.length(us), Ne.left.len(vs, hs, 1n))) : {n == 1n+Fl.Val.length(us) : Nat}}
  stuck.not(cs, hk, c2, Fl.Val.con{Ha.Nothing(), us}, v, (m, (%Ne.begins(cs, g, us, n, c2, d2, l2) : V.Eq(Fl.State.run(m, cs, _), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v)); t)), Ne.cut.stuck(bs, cs, k, vs, hs, z, n, c, c2, x, l, h, [P.Low.frame(cs)]))

def stuck.at(+bs: M.Bs(), +cs: M.Bs(), +hk: V.Has.hook(cs), +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, u: Ha.Runs(bs, cs, f, g),
  h: Sk.Sticks(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs), +m: Nat, +v: Fl.Val, +t: V.Eq(Fl.State.run(m, cs, Ha.Start(cs, g, Ro.Values.left(vs, hs, 1n))), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v))) -> Empty:
  (+n, (+c, (+c2, ((+d, +x), +d2)))) = u
  stuck.on(bs, cs, hk, k, vs, hs, g, z, n, c, c2, x, d2, Ne.enters(k, bs, f, n, c, vs, hs, d, h), m, v, t)

def stuck.has(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), h: Rf.Prog.has(Fs.Prog{st, ps}, Cu.End.call{}, Ha.Flow(~limits, st, ps)), +g: Nt.Fn, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +k: Nat,
  i: Nv.Is.cut(Fs.Prog{st, ps}, g, Pa.Offer{f, Ro.Values.left(vs, hs, 1n), hs}), +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, w: Sk.Sticks(k, Js.Raw(Fs.Prog{st, ps}), Fl.Step.ret(Js.Raw(Fs.Prog{st, ps}), Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs), +m: Nat, +v: Fl.Val,
  +t: V.Eq(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, Pa.Offer{f, Ro.Values.left(vs, hs, 1n), hs}, m), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v))) -> Empty:
  (a, hk) = h
  +n = Fl.Val.length(Ro.Values.left(vs, hs, 1n))
  stuck.at(Js.Raw(Fs.Prog{st, ps}), Ha.Flow(~limits, st, ps), Ha.hook.has(Ha.Flow(~limits, st, ps), hk), k, f, vs, hs, g, z, Ha.runs.in(st, ps, ok, Ha.Flow(~limits, st, ps), f, g, n, a, Cr.has.in(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), f, g, n, i)), w, m, v, t)

def stuck(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +i: Tg.Bytes(), +rs: Bs(), u: Pa.Offer, h: Nv.Stuck(Fs.Prog{st, ps}, i, rs, u), +g: Nt.Fn, cut: Nv.Is.cut(Fs.Prog{st, ps}, g, u), +m: Nat, +v: Fl.Val,
  t: V.Eq(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, u, m), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v))) -> Empty:
  match u h cut t:
    case Pa.Offer{+f, +us, +hs} Tuple{+path, Tuple{+vs, Tuple{+gs, Tuple{+k, Tuple{+e, Tuple{+a, Tuple{+eq, w}}}}}}} cut t:
      +p = {Fs.Prog{st, ps} : Fs.Prog}
      stuck.has(~limits, st, ps, ok, Rf.has(~limits, p, Cu.End.call{}, Rf.flow(~limits, p, Cu.End.call{}, ok, ap)), g, f, vs, hs, k, (%eq : Nv.Is.cut(p, g, Pa.Offer{f, _, hs}); cut),
        Ne.zero.in(gs, hs, Ne.place.zero(f, vs, gs, Pp.path.ok(Js.Raw(p), path, i, rs, Pa.Place{Fl.Frame{f, vs}, gs}, e)), a), w, m, v, (%eq : V.Eq(Nv.Helper.at(~limits, p, g, Pa.Offer{f, _, hs}, m), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v)); t))

# The value of a helper
# ---------------------

def needed(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +t: Pa.Offer, n: Nv.Needed(q, i, rs, t), a: Nl.Starts(False{}, Fs.Prog.blocks(q), i, rs), b: Nl.Starts(True{}, Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, t), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~limits, q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> T(Fl.Val.is_term(v)):
  (+path, n1) = n
  (+k, +of) = n1
  +bs = Fs.Prog.blocks(q)
  value.place(Pa.Path.fork(bs, path, i, rs), bs, Nl.has.app(q), path, i, rs, k, t, {==}, of, v, b,
    given(k, bs, t, v, Nh.place.called(Pa.Path.fork(bs, path, i, rs), bs, path, i, rs, k, t, {==}, of, Nl.all(bs, Nl.has.app(q), i, rs, a)), Ha.answer(~limits, q, ok, ap, path, i, rs, k, t, of, g, cut, m, v, h)))

def stuck.gives(~limits: Cfg.Limits, q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +t: Pa.Offer, s: Nv.Stuck(q, i, rs, t), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, t), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~limits, q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> Empty:
  match q:
    case Fs.Prog{+st, +ps}:
      +p = {Fs.Prog{st, ps} : Fs.Prog}
      stuck(~limits, st, ps, ok, ap, i, rs, t, s, g, cut, m, v, Equal.trans(Fl.Step, Nv.Helper.at(~limits, p, g, t, m), Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, p, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v), h,
        Ha.gives.at(~limits, p, Rf.has(~limits, p, Cu.End.call{}, Rf.flow(~limits, p, Cu.End.call{}, ok, ap)), v)))

# FACT: what the helper of a real offer gives to its hook is a term
def value(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +u: Pa.Offer, r: Nv.Real(q, i, rs, u), a: Nl.Starts(False{}, Fs.Prog.blocks(q), i, rs), b: Nl.Starts(True{}, Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~limits, q, g, u, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> T(Fl.Val.is_term(v)):
  match r:
    case Inl{n}:
      needed(~limits, q, ok, ap, i, rs, u, n, a, b, g, cut, m, v, h)
    case Inr{s}:
      Empty.absurd(T(Fl.Val.is_term(v)), stuck.gives(~limits, q, ok, ap, i, rs, u, s, g, cut, m, v, h))

# The law
# -------

def turns(~limits: Cfg.Limits, +kd: Bool, +q: Fs.Prog, +p: Tg.Bytes(), +i: Tg.Bytes(), +rs: Bs(), h: Nl.Turns.live(~limits, kd), good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs})) -> Nl.Starts(kd, Fs.Prog.blocks(q), i, rs):
  (+n, (+ds, (+hs, (+read, (+ok, (+eq, (+fine, +apart))))))) = good
  h(n)(ds)(hs)(q)(p)(read)(ok)(eq)(apart)(fine)(i)(rs)

def good.fine(~limits: Cfg.Limits, +q: Fs.Prog, +p: Tg.Bytes(), +i: Tg.Bytes(), +rs: Bs(), good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs})) -> K.P2(T(Fs.Prog.is_ok(q)), T(Ck.Apart(q))):
  (_, (_, (_, (_, (_, (_, a)))))) = good
  a

def value.good(~limits: Cfg.Limits, +q: Fs.Prog, +i: Tg.Bytes(), +rs: Bs(), k: K.P2(T(Fs.Prog.is_ok(q)), T(Ck.Apart(q))), +u: Pa.Offer, r: Nv.Real(q, i, rs, u), a: Nl.Starts(False{}, Fs.Prog.blocks(q), i, rs), b: Nl.Starts(True{}, Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~limits, q, g, u, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> T(Fl.Val.is_term(v)):
  (+ok, +ap) = k
  value(~limits, q, ok, ap, i, rs, u, r, a, b, g, cut, m, v, h)

# FACT: Kinds.law, in its own text. The three premises are two facts: a function can be used only once
def kinds.law(~limits: Cfg.Limits, a: Nl.Turns.live(~limits, True{}), b: Nl.Turns.live(~limits, False{}), c: Nl.Turns.live(~limits, True{})) -> Sp.Kinds.law(~limits):
  (+q => +p => +i => +rs => +good => +path => +f => +vs => +gs => +e => frame(Fs.Prog.blocks(q), Nl.has.app(q), i, rs, turns(~limits, True{}, q, p, i, rs, a, good), path, f, vs, gs, e),
    +q => +p => +i => +rs => +good => +u => r => +g => +cut => +m => +v => +h => value.good(~limits, q, i, rs, good.fine(~limits, q, p, i, rs, good), u, r, turns(~limits, False{}, q, p, i, rs, b, good), turns(~limits, True{}, q, p, i, rs, c, good), g, cut, m, v, h))

# for the targets: turns_live.bend has the turns without the kinds, so only those with the kinds are open
def wasm.kinds(a: Nl.Turns.live(~Tune.limits(), True{}), c: Nl.Turns.live(~Tune.limits(), True{})) -> Sp.Kinds.law(~Tune.limits()):
  kinds.law(~Tune.limits(), a, Tl.wasm.turns(), c)

def spirv.kinds(a: Nl.Turns.live(~Tuns.limits(), True{}), c: Nl.Turns.live(~Tuns.limits(), True{})) -> Sp.Kinds.law(~Tuns.limits()):
  kinds.law(~Tuns.limits(), a, Tl.spirv.turns(), c)
