# Each place of a run goes on
# ===========================
#
# Never.law of steps.bend, between K and never_held.bend. Live(kd, d, s): the run from s is never wrong, and each frame that it pushes gets some value with
# which it goes on in the same way, d times. The premise Starts: each turn of the run is Live at its start, for all d. FACT all: then each place of
# the run is Held. The proof goes along the path of the place (../../../Pair/partner.bend).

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
import ./never_held.bend as Nh
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/program.bend as Pr
import ../../../Spirv/tuning.bend as Tuns
import ../../../Pair/proofs/partner.bend as Pp
import ../../../../Compiler/Native/proofs/terms.bend as Te
import ../../../../Compiler/Native/proofs/steps.bend as St
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../../Compiler/Native/proofs/below.bend as Bl
import ../../../../Compiler/Native/proofs/same_run.bend as Sm
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./cut_sticks.bend as Cy
import ./cut_first.bend as Cf

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MB() -> Data:
  Maybe<&2, Nc.Beside>

def MP() -> Data:
  Maybe<&2, Pa.Place>

def Bs() -> Data:
  List<&2, Tg.Bytes()>

# Live
# ----

# a question about a run
type Ask is Data:
  # is it wrong after n steps?
  Ask.wrong{n: Nat}
  # does it push the frame g with vs after n steps?
  Ask.push{n: Nat, g: Nt.Fn, as: List<&2, Fl.Atom>, c: Fl.Code, e: Fl.Val, vs: Fl.Val, fs: List<&2, Fl.Frame>}
  # does it push this frame, which a block with a cut pushes first, and return v to it m steps later, with ret a and the values u?
  Ask.back{n: Nat, g: Nt.Fn, as: List<&2, Fl.Atom>, c: Fl.Code, e: Fl.Val, vs: Fl.Val, fs: List<&2, Fl.Frame>, m: Nat, a: Fl.Atom, u: Fl.Val, v: Fl.Val}

def When(kd: Bool, b: Bool) -> Data:
  match kd:
    case True{}:
      T(b)
    case False{}:
      Unit

# what the answer says besides the value: with kd, a frame has terms and lists of terms, and a term comes back from the call of a cut
def Says(+kd: Bool, a: Ask) -> Data:
  match a:
    case Ask.push{_, _, _, _, _, vs, _}:
      When(kd, Sa.Levels.are_kinds(vs))
    case Ask.back{_, _, _, _, _, _, _, _, _, _, v}:
      When(kd, Fl.Val.is_term(v))
    case Ask.wrong{_}:
      T(False{})

def Ask.frames(a: Ask) -> Ac.Fs():
  match a:
    case Ask.push{_, g, _, _, _, vs, fs}:
      Con{Fl.Frame{g, vs}, fs}
    case Ask.back{_, g, _, _, _, vs, fs, _, _, _, _}:
      Con{Fl.Frame{g, vs}, fs}
    case Ask.wrong{_}:
      Nil{}

def Asks.push(+bs: M.Bs(), +s: Fl.Step, +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Ac.Fs()) -> Data:
  K.P2({Fl.State.run(n, bs, s) == Fl.Step.next{Fl.State{Fl.Code.push{g, as, c}, e, fs}} : Fl.Step}, {Fl.State.run(1n+n, bs, s) == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, vs}, fs}}} : Fl.Step})

# without kd nobody asks what comes back
def Asks(+kd: Bool, +bs: M.Bs(), +s: Fl.Step, a: Ask) -> Data:
  match a:
    case Ask.wrong{+n}:
      {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}
    case Ask.push{+n, +g, +as, +c, +e, +vs, +fs}:
      Asks.push(bs, s, n, g, as, c, e, vs, fs)
    case Ask.back{+n, +g, +as, +c, +e, +vs, +fs, +m, +a2, +u, +v}:
      K.P2(T(kd), K.P2(Asks.push(bs, s, n, g, as, c, e, vs, fs), K.P2(Cf.Offers(bs, g),
        K.P2({Fl.State.run(m, bs, Wa.St(c, e, Con{Fl.Frame{g, vs}, fs})) == Wa.St(Fl.Code.ret{a2}, u, Con{Fl.Frame{g, vs}, fs}) : Fl.Step}, {Fl.Atom.val(u, a2) == Some{v} : A.MV()}))))

# the answer to a question that holds: it is a push, and the frame gets the value y
def Live(+kd: Bool, d: Nat, +bs: M.Bs(), +s: Fl.Step) -> Type:
  match d:
    case 0n:
      Nh.Safe(bs, s)
    case 1n+p:
      @+a: Ask -> Asks(kd, bs, s, a) -> Says(kd, a) & Sigma<Fl.Val, y => Live(kd, p, bs, Fl.Step.ret(bs, y, Ask.frames(a)))>

def Gets(+kd: Bool, +d: Nat, +bs: M.Bs(), +g: Nt.Fn, +vs: Fl.Val, +fs: Ac.Fs()) -> Type:
  When(kd, Sa.Levels.are_kinds(vs)) & Sigma<Fl.Val, y => Live(kd, d, bs, Fl.Step.ret(bs, y, Con{Fl.Frame{g, vs}, fs}))>

def gets.of(+kd: Bool, +d: Nat, +bs: M.Bs(), +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Ac.Fs(),
  h: Says(kd, Ask.push{n, g, as, c, e, vs, fs}) & Sigma<Fl.Val, y => Live(kd, d, bs, Fl.Step.ret(bs, y, Ask.frames(Ask.push{n, g, as, c, e, vs, fs})))>) -> Gets(kd, d, bs, g, vs, fs):
  h

# the run pushes the frame g with vs
def gets(+kd: Bool, +d: Nat, +bs: M.Bs(), +s: Fl.Step, l: Live(kd, 1n+d, bs, s), +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Ac.Fs(),
  +q: {Fl.State.run(n, bs, s) == Fl.Step.next{Fl.State{Fl.Code.push{g, as, c}, e, fs}} : Fl.Step}, +v: {Fl.Atom.vals(e, as) == Some{vs} : A.MV()}) -> Gets(kd, d, bs, g, vs, fs):
  gets.of(kd, d, bs, n, g, as, c, e, vs, fs, l(Ask.push{n, g, as, c, e, vs, fs})((q, Equal.trans(Fl.Step, Fl.State.run(1n+n, bs, s), Fl.State.step(bs, Fl.State{Fl.Code.push{g, as, c}, e, fs}), Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, vs}, fs}}},
    P.next.run(n, bs, s, Fl.Code.push{g, as, c}, e, fs, q), Re.push.on(bs, g, as, c, e, vs, fs, v)))))

def fails.of(-G: Type, +kd: Bool, +d: Nat, +bs: M.Bs(), +n: Nat, h: Says(kd, Ask.wrong{n}) & Sigma<Fl.Val, y => Live(kd, d, bs, Fl.Step.ret(bs, y, Ask.frames(Ask.wrong{n})))>) -> G:
  (e, _) = h
  K.ff(G, e)

# it is never wrong
def fails(-G: Type, +kd: Bool, +d: Nat, +bs: M.Bs(), +s: Fl.Step, l: Live(kd, 1n+d, bs, s), w: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}>) -> G:
  (+n, e) = w
  fails.of(G, kd, d, bs, n, l(Ask.wrong{n})(e))

# the frame f of a place, with real values ws in the place of its holes, is Live
def Held(+kd: Bool, +d: Nat, +bs: M.Bs(), p: Pa.Place) -> Type:
  match p:
    case Pa.Place{Fl.Frame{+f, +vs}, +gs}:
      Sigma<Fl.Val, y => Sigma<Fl.Val, ws => Sigma<Ac.Fs(), fs => K.P2(A.Same(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}), When(kd, Sa.Levels.are_kinds(ws))) & Live(kd, d, bs, Nh.On(bs, f, ws, y, fs))>>>

# The push of a call
# ------------------

# the state s pushes the frame of r, and then the code of r starts
def Pushes(+s: Fl.Step, r: Nc.Beside, +fs: Ac.Fs()) -> Data:
  match r:
    case Nc.Beside{+c, +e, _, Fl.Frame{+g, +vs}, _, +js}:
      A.Ex(List<&2, Fl.Atom>, as => K.P2({s == Fl.Step.next{Fl.State{Fl.Code.push{g, as, c}, e, List.append(&2, Fl.Frame, js, fs)}} : Fl.Step}, {Fl.Atom.vals(e, as) == Some{vs} : A.MV()}))

def push.is(+g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +c: Fl.Code, +u: Fl.Val, +hs: Nc.Holes(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +js2: Ac.Fs(),
  h: K.P2({d == c : Fl.Code}, K.P2({e == u : Fl.Val}, K.P2({g == f : Nt.Fn}, K.P2({Fl.Atom.vals(e, as) == Some{vs} : A.MV()}, K.P2({gs == Nc.Holes.frame(as, hs) : Nc.Holes()}, {js == js2 : Ac.Fs()})))))) ->
  Pushes(Wa.St(Fl.Code.push{g, as, d}, e, js), Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}):
  (+e1, (+e2, (+e3, (+e4, (_, +e5))))) = h
  %e1 : Pushes(Wa.St(Fl.Code.push{g, as, d}, e, js), Nc.Beside{_, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{})
  %e2 : Pushes(Wa.St(Fl.Code.push{g, as, d}, e, js), Nc.Beside{d, _, hs, Fl.Frame{f, vs}, gs, js2}, Nil{})
  %e3 : Pushes(Wa.St(Fl.Code.push{g, as, d}, e, js), Nc.Beside{d, e, hs, Fl.Frame{_, vs}, gs, js2}, Nil{})
  %e5 : Pushes(Wa.St(Fl.Code.push{g, as, d}, e, js), Nc.Beside{d, e, hs, Fl.Frame{g, vs}, gs, _}, Nil{})
  (as, (Equal.cong(Ac.Fs(), Fl.Step, z => Wa.St(Fl.Code.push{g, as, d}, e, z), js, List.append(&2, Fl.Frame, js, Nil{}), Equal.sym(Ac.Fs(), List.append(&2, Fl.Frame, js, Nil{}), js, K.app.nil(Fl.Frame, js))), e4))

def pushes.of(s: Fl.Step, r: Nc.Beside, h: St.At(s, r)) -> Pushes(s, r, Nil{}):
  match s r:
    case Fl.Step.next{Fl.State{Fl.Code.push{+g, +as, +d}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      push.is(g, as, d, e, js, c, u, hs, f, vs, gs, js2, h)
    case Fl.Step.next{Fl.State{Fl.Code.op{+x1, +x2}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.op{x1, x2}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.open{+x1, +x2}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.open{x1, x2}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.split{+x1, +x2, +x3}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.split{x1, x2, x3}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.unpair{+x1, +x2}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.unpair{x1, x2}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.pair{+x1, +x2, +x3}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.pair{x1, x2, x3}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.data{+x1, +x2}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.data{x1, x2}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.rfl{+x1, +x2}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.rfl{x1, x2}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.mat{+x1, +x2, +x3, +x4}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.mat{x1, x2, x3, x4}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.norm{+x1, +x2}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.norm{x1, x2}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.more{+x1, +x2, +x3}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.more{x1, x2, x3}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.arm{+x1, +x2, +x3, +x4, +x5, +x6}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.arm{x1, x2, x3, x4, x5, x6}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.num{+x1, +x2, +x3, +x4}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.num{x1, x2, x3, x4}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.test{+x1, +x2, +x3, +x4, +x5}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.test{x1, x2, x3, x4, x5}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.len{+x1, +x2, +x3}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.len{x1, x2, x3}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.at{+x1, +x2, +x3, +x4, +x5}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.at{x1, x2, x3, x4, x5}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.put{+x1, +x2, +x3, +x4, +x5, +x6}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.put{x1, x2, x3, x4, x5, x6}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.ret{+x1}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.ret{x1}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.eval{+x1}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.eval{x1}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.app{+x1, +x2, +x3}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.app{x1, x2, x3}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.apply{+x1, +x2, +x3}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.apply{x1, x2, x3}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.jump{+x1, +x2}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.jump{x1, x2}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.min{+x1, +x2}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.min{x1, x2}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.next{Fl.State{Fl.Code.stuck{}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.next{Fl.State{Fl.Code.stuck{}, e, js}}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.done{+v} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.done{v}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.stuck{} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.stuck{}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)
    case Fl.Step.wrong{} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Pushes(Fl.Step.wrong{}, Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}, Nil{}), h)

# the call r that is found in at most k steps: some step pushes its frame
def Reached(+bs: M.Bs(), +s: Fl.Step, +r: Nc.Beside) -> Data:
  A.Ex(Nat, j => Pushes(Fl.State.run(j, bs, s), r, Nil{}))

def reached.next(+bs: M.Bs(), +s: Fl.State, +r: Nc.Beside, h: Reached(bs, Fl.State.step(bs, s), r)) -> Reached(bs, Fl.Step.next{s}, r):
  (+j, e) = h
  (1n+j, e)

def reached.or(b: MB(), z: Maybe<&2, Nc.Holes()>, +m: Nat, +bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +hs: Nc.Holes(), +r: Nc.Beside, +qb: {Nc.Beside.here(c, e, hs, js) == b : MB()},
  h: {Nc.Beside.or(b, z, x => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), x)) == Some{r} : MB()}, ih: @+x: Nc.Holes() -> {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), x) == Some{r} : MB()} -> Reached(bs, Fl.State.step(bs, Fl.State{c, e, js}), r)) ->
  Reached(bs, Wa.St(c, e, js), r):
  match b z:
    case Some{+x} Some{+y}:
      (0n, pushes.of(Wa.St(c, e, js), r, St.here.at(c, e, hs, js, r, Equal.trans(MB(), Nc.Beside.here(c, e, hs, js), Some{x}, Some{r}, qb, h))))
    case Some{+x} None{}:
      (0n, pushes.of(Wa.St(c, e, js), r, St.here.at(c, e, hs, js, r, Equal.trans(MB(), Nc.Beside.here(c, e, hs, js), Some{x}, Some{r}, qb, h))))
    case None{} Some{+y}:
      reached.next(bs, Fl.State{c, e, js}, r, ih(y)(h))
    case None{} None{}:
      K.none.some(Nc.Beside, Reached(bs, Wa.St(c, e, js), r), r, h)

def reached(k: Nat, +bs: M.Bs(), s: Fl.Step, +hs: Nc.Holes(), +r: Nc.Beside, h: {Nc.Beside.find(k, bs, s, hs) == Some{r} : MB()}) -> Reached(bs, s, r):
  match k s:
    case 0n +s0:
      K.none.some(Nc.Beside, Reached(bs, s0, r), r, h)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      reached.or(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), m, bs, c, e, js, hs, r, {==}, h, +x => g => reached(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), x, r, g))
    case 1n+(+m) Fl.Step.done{+v}:
      K.none.some(Nc.Beside, Reached(bs, Fl.Step.done{v}, r), r, h)
    case 1n+(+m) Fl.Step.stuck{}:
      K.none.some(Nc.Beside, Reached(bs, Fl.Step.stuck{}, r), r, h)
    case 1n+(+m) Fl.Step.wrong{}:
      K.none.some(Nc.Beside, Reached(bs, Fl.Step.wrong{}, r), r, h)

# the same with the frames fs below
def Comes(+bs: M.Bs(), +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs()) -> Data:
  A.Ex(Nat, j => Pushes(Fl.State.run(j, bs, s), r, fs))

def comes.over(+j: Nat, +bs: M.Bs(), +s: Fl.Step, r: Nc.Beside, +fs: Ac.Fs(), h: Pushes(Fl.State.run(j, bs, s), r, Nil{})) -> Pushes(Fl.State.run(j, bs, Bl.Over(bs, s, fs)), r, fs):
  match r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js}:
      (+as, (+q, +v)) = h
      (as, (Bl.run(j, bs, s, fs, Fl.State{Fl.Code.push{g, as, c}, e, js}, Equal.trans(Fl.Step, Fl.State.run(j, bs, s), Wa.St(Fl.Code.push{g, as, c}, e, List.append(&2, Fl.Frame, js, Nil{})), Wa.St(Fl.Code.push{g, as, c}, e, js), q,
        Equal.cong(Ac.Fs(), Fl.Step, z => Wa.St(Fl.Code.push{g, as, c}, e, z), List.append(&2, Fl.Frame, js, Nil{}), js, K.app.nil(Fl.Frame, js)))), v))

def comes.on(+bs: M.Bs(), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +r: Nc.Beside, h: Reached(bs, Fl.Step.ret(bs, y, [Fl.Frame{f, ws}]), r)) -> Comes(bs, Nh.On(bs, f, ws, y, fs), r, fs):
  (+j, e) = h
  (j, (%Equal.sym(Fl.Step, Fl.Step.ret(bs, y, Con{Fl.Frame{f, ws}, fs}), Bl.Over(bs, Fl.Step.ret(bs, y, [Fl.Frame{f, ws}]), fs), Bl.ret(bs, [Fl.Frame{f, ws}], fs, y)) : Pushes(Fl.State.run(j, bs, _), r, fs);
    comes.over(j, bs, Fl.Step.ret(bs, y, [Fl.Frame{f, ws}]), r, fs, e)))

# The call beside a place
# -----------------------

# the place p has the call b beside it. r is the same call with the real values, and the run from s pushes its frame
def Met(+kd: Bool, +d: Nat, +bs: M.Bs(), +b: Nc.Beside) -> Type:
  Sigma<Fl.Step, s => Sigma<Nc.Beside, r => Sigma<Ac.Fs(), fs => K.P2(Wa.Like(b, r), Comes(bs, s, r, fs)) & Live(kd, d, bs, s)>>>

def met.comes(+kd: Bool, +d: Nat, +k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), h: Nc.Beside.comes(k, bs, gs, b, Fl.Frame{f, ws}, y), l: Live(kd, d, bs, Nh.On(bs, f, ws, y, fs))) -> Met(kd, d, bs, b):
  (+r, h1) = h
  (+e, h2) = h1
  (k2, _) = h2
  (Nh.On(bs, f, ws, y, fs), (r, (fs, ((Hs.like.data(b, r, k2), comes.on(bs, f, ws, y, fs, r, reached(k, bs, Fl.Step.ret(bs, y, [Fl.Frame{f, ws}]), gs, r, e))), l))))

def met.ends(+kd: Bool, +d: Nat, +k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), h: Cc.Ends(k, bs, gs, b, f, ws, y), l: Live(kd, 1n+d, bs, Nh.On(bs, f, ws, y, fs))) -> Met(kd, 1n+d, bs, b):
  match h:
    case Inl{x}:
      (_, w) = x
      fails(Met(kd, 1n+d, bs, b), kd, d, bs, Nh.On(bs, f, ws, y, fs), l, w(fs))
    case Inr{c}:
      met.comes(kd, 1n+d, k, bs, gs, b, f, ws, y, fs, c, l)

def met(+kd: Bool, +d: Nat, +k: Nat, +bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +b: Nc.Beside, +e: {Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}) == Some{b} : MB()}, h: Held(kd, 1n+d, bs, Pa.Place{Fl.Frame{f, vs}, gs})) -> Met(kd, 1n+d, bs, b):
  (+y, h1) = h
  (+ws, h2) = h1
  (+fs, h3) = h2
  (h4, l) = h3
  (+s, _) = h4
  +x = {Pp.exact.find(k, bs, Pp.Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), gs, b, Pp.beside.exact(k, bs, Fl.Frame{f, vs}, gs, b, e)) : {Nc.Frame.beside(1n+k, bs, gs, Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : MB()}}
  met.ends(kd, d, 1n+k, bs, gs, b, f, ws, y, fs, Cc.both(1n+k, bs, gs, f, vs, Fl.Val.opq{}, b, x, H.offer.free(1n+k, bs, f, vs, gs, Fl.Val.opq{}, b, x), ws, y, s), l)

# The next place
# --------------

def first.at(+gs: Nc.Holes(), +y: Fl.Val, +vs: Fl.Val, +ws: Fl.Val, i: Nat, +z: T(Nc.Holes.has(gs, 0n)), h: {Nc.Holes.has(gs, i) == False{} : Bool}, a: {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, i) == Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, ws}, i) : A.MV()}) ->
  {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, i) == Fl.Val.at(Fl.Val.con{y, ws}, i) : A.MV()}:
  match i:
    case 0n:
      K.ft({Some{Fl.Val.opq{}} == Some{y} : A.MV()}, Equal.trans(Bool, True{}, Nc.Holes.has(gs, 0n), False{}, Equal.sym(Bool, Nc.Holes.has(gs, 0n), True{}, z), h))
    case 1n+(+p):
      a

def first(+gs: Nc.Holes(), +y: Fl.Val, +vs: Fl.Val, +ws: Fl.Val, +z: T(Nc.Holes.has(gs, 0n)), +s: A.Same(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws})) -> A.Same(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}):
  A.same.of(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}, (A.same.length(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}, s), +i => +h => first.at(gs, y, vs, ws, i, z, h, A.same.at(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}, i, s, h))))

def next.gets(+kd: Bool, +d: Nat, +bs: M.Bs(), +g: Nt.Fn, +vs: Fl.Val, +ws: Fl.Val, +gs: Nc.Holes(), +fs: Ac.Fs(), +z: T(Nc.Holes.has(gs, 0n)), +s: A.Same(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}), h: Gets(kd, d, bs, g, ws, fs)) -> Held(kd, d, bs, Pa.Place{Fl.Frame{g, vs}, gs}):
  (w, h1) = h
  (+y, l) = h1
  (y, (ws, (fs, ((first(gs, y, vs, ws, z, s), w), l))))

def Next.place(b: Nc.Beside) -> Pa.Place:
  match b:
    case Nc.Beside{_, _, _, g, gs, _}:
      Pa.Place{g, gs}

def next.held(+kd: Bool, +d: Nat, +bs: M.Bs(), b: Nc.Beside, r: Nc.Beside, +s: Fl.Step, +fs: Ac.Fs(), f: St.Fit(b), k: Wa.Like(b, r), h: Comes(bs, s, r, fs), l: Live(kd, 1n+d, bs, s)) -> Held(kd, d, bs, Next.place(b)):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+c2, +u, +hs2, Fl.Frame{+g2, +ws}, +gs2, +js2}:
      (z, _) = f
      (_, (_, (+eg, (_, (_, a))))) = k
      (+j, (+as, (+q, +v))) = h
      next.gets(kd, d, bs, g, vs, ws, gs, List.append(&2, Fl.Frame, js2, fs), z, a, (%Equal.sym(Nt.Fn, g, g2, eg) : Gets(kd, d, bs, _, ws, List.append(&2, Fl.Frame, js2, fs)); gets(kd, d, bs, s, l, j, g2, as, c2, u, ws, List.append(&2, Fl.Frame, js2, fs), q, v)))

def next.met(+kd: Bool, +d: Nat, +bs: M.Bs(), +b: Nc.Beside, f: St.Fit(b), h: Met(kd, 1n+d, bs, b)) -> Held(kd, d, bs, Next.place(b)):
  (+s, h1) = h
  (+r, h2) = h1
  (+fs, h3) = h2
  (a, l) = h3
  (k, c) = a
  next.held(kd, d, bs, b, r, s, fs, f, k, c, l)

def next.is(+kd: Bool, +d: Nat, +bs: M.Bs(), b: Nc.Beside, +p: Pa.Place, e: {Pa.Next.fork(Some{b}) == Some{p} : MP()}, h: Held(kd, d, bs, Next.place(b))) -> Held(kd, d, bs, p):
  match b:
    case Nc.Beside{+c, +u, +hs, +g, +gs, +js}:
      %K.some.inj(Pa.Place, Pa.Place{g, gs}, p, e) : Held(kd, d, bs, _)
      h

# A place of the call
# -------------------

# the run of the code c without holes, as names
def Count(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), h: Sm.Runs(bs, n, c, e, hs, Nil{})) -> Nat:
  (m, _) = h
  m

def Spot(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), h: Sm.Runs(bs, n, c, e, hs, Nil{})) -> Sm.Spot:
  (_, h1) = h
  (o, _) = h1
  o

def SpotOf(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs)) -> Sm.Spot:
  Spot(bs, n, c, e, hs, Sm.runs(bs, n, c, e, hs, Nil{}, q))

def CountOf(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs)) -> Nat:
  Count(bs, n, c, e, hs, Sm.runs(bs, n, c, e, hs, Nil{}, q))

def spot.after(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), h: Sm.Runs(bs, n, c, e, hs, Nil{})) -> K.P2(T(Sm.Spot.is_after(Spot(bs, n, c, e, hs, h), Count(bs, n, c, e, hs, h), n)), Sm.Spot.sees(Spot(bs, n, c, e, hs, h))):
  match h:
    case Tuple{+m, Tuple{+o, Tuple{a, _}}}:
      a

def spot.holds(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), h: Sm.Runs(bs, n, c, e, hs, Nil{}), +u: Fl.Val, s: A.Same(hs, e, u), +f: Fl.Frame, +fs: Ac.Fs()) ->
  Sm.Spot.holds(Spot(bs, n, c, e, hs, h), bs, f, fs, Fl.State.run(Count(bs, n, c, e, hs, h), bs, Wa.St(c, u, Con{f, fs}))):
  match h:
    case Tuple{+m, Tuple{+o, Tuple{_, g}}}:
      g(u)(s)(f)(fs)

# after n steps the run has the frame f2 with v2 to push, on the frames js and fs
def Late(+bs: M.Bs(), +n: Nat, +s: Fl.Step, +f2: Nt.Fn, +v2: Fl.Val, +fs: Ac.Fs()) -> Data:
  A.Ex(List<&2, Fl.Atom>, as => A.Ex(Fl.Code, d => A.Ex(Fl.Val, u => A.Ex(Ac.Fs(), js => K.P2({Fl.State.run(n, bs, s) == Fl.Step.next{Fl.State{Fl.Code.push{f2, as, d}, u, List.append(&2, Fl.Frame, js, fs)}} : Fl.Step}, {Fl.Atom.vals(u, as) == Some{v2} : A.MV()})))))

def is.next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

def code.of(s: Fl.Step) -> Fl.Code:
  match s:
    case Fl.Step.next{Fl.State{c, _, _}}:
      c
    case _:
      Fl.Code.stuck{}

def vals.of(s: Fl.Step) -> Fl.Val:
  match s:
    case Fl.Step.next{Fl.State{_, e, _}}:
      e
    case _:
      Fl.Val.nil{}

def sees.push(+g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), h: Ac.Sees(Fl.Code.push{g, as, d}, hs)) -> T(Nc.Atoms.are_there(as, hs)):
  (a, _) = h
  a

# both environments are like e, so they give the atoms the same values
def vals.same(+hs: Nc.Holes(), +e: Fl.Val, +v: Fl.Val, +u: Fl.Val, +as: List<&2, Fl.Atom>, +ws: Fl.Val, +s: A.Same(hs, e, v), +t: A.Same(hs, e, u), +y: T(Nc.Atoms.are_there(as, hs)), w: {Fl.Atom.vals(v, as) == Some{ws} : A.MV()}) -> {Fl.Atom.vals(u, as) == Some{ws} : A.MV()}:
  Equal.trans(A.MV(), Fl.Atom.vals(u, as), Fl.Atom.vals(e, as), Some{ws}, Equal.sym(A.MV(), Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), Te.atoms.same(hs, e, u, as, t, y)), Equal.trans(A.MV(), Fl.Atom.vals(e, as), Fl.Atom.vals(v, as), Some{ws}, Te.atoms.same(hs, e, v, as, s, y), w))

def stuck.stays(m: Nat, +bs: M.Bs()) -> {is.next(Fl.State.run(m, bs, Fl.Step.stuck{})) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def wrong.stays(m: Nat, +bs: M.Bs()) -> {is.next(Fl.State.run(m, bs, Fl.Step.wrong{})) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the run ended before, so it does not push after n steps
def ended.not(-G: Type, +m: Nat, +n: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +u: Fl.State, l: T(Nat.is_le(m, n)), a: {Fl.State.run(m, bs, s) == t : Fl.Step}, z: @+i: Nat -> {is.next(Fl.State.run(i, bs, t)) == False{} : Bool}, q: {Fl.State.run(n, bs, s) == Fl.Step.next{u} : Fl.Step}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, is.next(Fl.State.run(Nat.sub(n, m), bs, t)), False{},
    Equal.cong(Fl.Step, Bool, x => is.next(x), Fl.Step.next{u}, Fl.State.run(Nat.sub(n, m), bs, t), Equal.trans(Fl.Step, Fl.Step.next{u}, Fl.State.run(n, bs, s), Fl.State.run(Nat.sub(n, m), bs, t), Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.Step.next{u}, q), V.run.on(m, n, bs, s, t, l, a))), z(Nat.sub(n, m))))

def over.t(js: Ac.Fs(), -G: Type, +i: Nat, +bs: M.Bs(), +z: Fl.Val, +c: Fl.Code, +u: Fl.Val, h: V.Eq(Fl.State.run(i, bs, V.At(V.T.code(), V.T.rest(), z)), Wa.St(c, u, List.append(&2, Fl.Frame, js, [V.T()])))) -> G:
  match js:
    case Nil{}:
      H.after.not(G, i, bs, V.T.code(), V.T.rest(), z, V.t.stops(bs), c, u, V.T(), Nil{}, h)
    case Con{+g, +rest}:
      H.after.not(G, i, bs, V.T.code(), V.T.rest(), z, V.t.stops(bs), c, u, g, List.append(&2, Fl.Frame, rest, [V.T()]), h)

def late.on(+bs: M.Bs(), +n: Nat, +m: Nat, +s: Fl.Step, +t: Fl.Step, +f2: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +v: Fl.Val, +v2: Fl.Val, +js: Ac.Fs(), +fs: Ac.Fs(), +c3: Fl.Code, +e3: Fl.Val, +hs3: Nc.Holes(), +js3: Ac.Fs(), +mn: {m == n : Nat},
  +q: {Fl.State.run(n, bs, s) == Wa.St(Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])) : Fl.Step}, +w: {Fl.Atom.vals(v, as) == Some{v2} : A.MV()}, +y: Ac.Sees(c3, hs3),
  a: A.Ex(Fl.Val, u => K.P2(A.Same(hs3, e3, u), {Fl.State.run(m, bs, s) == Wa.St(c3, u, List.append(&2, Fl.Frame, js3, [V.T()])) : Fl.Step})), b: A.Ex(Fl.Val, u => K.P2(A.Same(hs3, e3, u), {Fl.State.run(m, bs, t) == Wa.St(c3, u, List.append(&2, Fl.Frame, js3, fs)) : Fl.Step}))) ->
  Late(bs, n, t, f2, v2, fs):
  (+u0, (+s0, +a0)) = a
  (+u1, (+s1, +b1)) = b
  +x = {Equal.trans(Fl.Step, Wa.St(Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])), Fl.State.run(n, bs, s), Wa.St(c3, u0, List.append(&2, Fl.Frame, js3, [V.T()])), Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Wa.St(Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])), q),
    (%mn : {Fl.State.run(_, bs, s) == Wa.St(c3, u0, List.append(&2, Fl.Frame, js3, [V.T()])) : Fl.Step}; a0)) : {Wa.St(Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])) == Wa.St(c3, u0, List.append(&2, Fl.Frame, js3, [V.T()])) : Fl.Step}}
  +ec = {Equal.cong(Fl.Step, Fl.Code, z => code.of(z), Wa.St(Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])), Wa.St(c3, u0, List.append(&2, Fl.Frame, js3, [V.T()])), x) : {Fl.Code.push{f2, as, d} == c3 : Fl.Code}}
  +ev = {Equal.cong(Fl.Step, Fl.Val, z => vals.of(z), Wa.St(Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])), Wa.St(c3, u0, List.append(&2, Fl.Frame, js3, [V.T()])), x) : {v == u0 : Fl.Val}}
  +there = {sees.push(f2, as, d, hs3, (%Equal.sym(Fl.Code, Fl.Code.push{f2, as, d}, c3, ec) : Ac.Sees(_, hs3); y)) : T(Nc.Atoms.are_there(as, hs3))}
  (as, (d, (u1, (js3, ((%Equal.sym(Fl.Code, Fl.Code.push{f2, as, d}, c3, ec) : {Fl.State.run(n, bs, t) == Fl.Step.next{Fl.State{_, u1, List.append(&2, Fl.Frame, js3, fs)}} : Fl.Step}; (%mn : {Fl.State.run(_, bs, t) == Wa.St(c3, u1, List.append(&2, Fl.Frame, js3, fs)) : Fl.Step}; b1)),
    vals.same(hs3, e3, v, u1, as, v2, (%Equal.sym(Fl.Val, v, u0, ev) : A.Same(hs3, e3, _); s0), s1, there, w))))))

def late.spot(o: Sm.Spot, +bs: M.Bs(), +ha: V.Has.app(bs), +n: Nat, +m: Nat, +s: Fl.Step, +t: Fl.Step, +f2: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +v: Fl.Val, +v2: Fl.Val, +js: Ac.Fs(), +g: Fl.Frame, +fs: Ac.Fs(),
  +q: {Fl.State.run(n, bs, s) == Wa.St(Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])) : Fl.Step}, +w: {Fl.Atom.vals(v, as) == Some{v2} : A.MV()}, k: K.P2(T(Sm.Spot.is_after(o, m, n)), Sm.Spot.sees(o)),
  a: Sm.Spot.holds(o, bs, V.T(), Nil{}, Fl.State.run(m, bs, s)), b: Sm.Spot.holds(o, bs, g, fs, Fl.State.run(m, bs, t))) -> Late(bs, n, t, f2, v2, Con{g, fs}):
  match o k:
    case Sm.Spot.on{+c3, +e3, +hs3, +js3} Tuple{+l, +y}:
      late.on(bs, n, m, s, t, f2, as, d, v, v2, js, Con{g, fs}, c3, e3, hs3, js3, K.eq.nat(m, n, l), q, w, y, a, b)
    case Sm.Spot.back{+z} Tuple{+l, _}:
      over.t(js, Late(bs, n, t, f2, v2, Con{g, fs}), Nat.sub(n, m), bs, z, Fl.Code.push{f2, as, d}, v, Equal.trans(Fl.Step, Fl.State.run(Nat.sub(n, m), bs, V.At(V.T.code(), V.T.rest(), z)), Fl.State.run(n, bs, s), Wa.St(Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])),
        Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(Nat.sub(n, m), bs, V.At(V.T.code(), V.T.rest(), z)), V.run.on(m, n, bs, s, V.At(V.T.code(), V.T.rest(), z), l, Equal.trans(Fl.Step, Fl.State.run(m, bs, s), Fl.Step.ret(bs, z, [V.T()]), V.At(V.T.code(), V.T.rest(), z), a, V.t.ends(bs, ha)(z)))), q))
    case Sm.Spot.stuck{} Tuple{+l, _}:
      ended.not(Late(bs, n, t, f2, v2, Con{g, fs}), m, n, bs, s, Fl.Step.stuck{}, Fl.State{Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])}, l, a, +i => stuck.stays(i, bs), q)
    case Sm.Spot.wrong{} Tuple{+l, _}:
      ended.not(Late(bs, n, t, f2, v2, Con{g, fs}), m, n, bs, s, Fl.Step.wrong{}, Fl.State{Fl.Code.push{f2, as, d}, v, List.append(&2, Fl.Frame, js, [V.T()])}, l, a, +i => wrong.stays(i, bs), q)

# the state t pushes the frame x, and x is what Step.fork gives
def Forks(+t: Fl.Step, +f2: Nt.Fn, +v2: Fl.Val) -> Data:
  A.Ex(List<&2, Fl.Atom>, as => A.Ex(Fl.Code, d => A.Ex(Fl.Val, u => A.Ex(Ac.Fs(), js => K.P2({t == Wa.St(Fl.Code.push{f2, as, d}, u, js) : Fl.Step}, {Fl.Atom.vals(u, as) == Some{v2} : A.MV()})))))

# the call b, over no frame, pushes the frame f2 with v2 after n steps. So does the real call, with other values in its holes and over the frames g, fs
def late(+bs: M.Bs(), +ha: V.Has.app(bs), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +u: Fl.Val, +s: A.Same(hs, e, u), +g: Fl.Frame, +fs: Ac.Fs(), +f2: Nt.Fn, +v2: Fl.Val, h: Forks(Fl.State.run(n, bs, Wa.St(c, e, Nil{})), f2, v2)) ->
  Late(bs, n, Wa.St(c, u, Con{g, fs}), f2, v2, Con{g, fs}):
  (+as, (+d, (+v, (+js, (+p, +w))))) = h
  late.spot(SpotOf(bs, n, c, e, hs, q), bs, ha, n, CountOf(bs, n, c, e, hs, q), Wa.St(c, e, [V.T()]), Wa.St(c, u, Con{g, fs}), f2, as, d, v, v2, js, g, fs, Bl.run(n, bs, Wa.St(c, e, Nil{}), [V.T()], Fl.State{Fl.Code.push{f2, as, d}, v, js}, p), w,
    spot.after(bs, n, c, e, hs, Sm.runs(bs, n, c, e, hs, Nil{}, q)), spot.holds(bs, n, c, e, hs, Sm.runs(bs, n, c, e, hs, Nil{}, q), e, A.same.refl(hs, e), V.T(), Nil{}), spot.holds(bs, n, c, e, hs, Sm.runs(bs, n, c, e, hs, Nil{}, q), u, s, g, fs))

# Step.fork
# ---------

def Fork.is(+t: Fl.Step, p: Pa.Place) -> Data:
  match p:
    case Pa.Place{Fl.Frame{+f, +vs}, +gs}:
      K.P2({gs == [0n] : Nc.Holes()}, Forks(t, f, vs))

def fork.push(m: A.MV(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +p: Pa.Place, +v: {Fl.Atom.vals(e, as) == m : A.MV()}, h: {Maybe.bind(&2, Fl.Val, Pa.Place, m, vs => Some{Pa.Place{Fl.Frame{g, vs}, [0n]}}) == Some{p} : MP()}) -> Fork.is(Wa.St(Fl.Code.push{g, as, d}, e, js), p):
  match m:
    case Some{+vs}:
      %K.some.inj(Pa.Place, Pa.Place{Fl.Frame{g, vs}, [0n]}, p, h) : Fork.is(Wa.St(Fl.Code.push{g, as, d}, e, js), _)
      ({==}, (as, (d, (e, (js, ({==}, v))))))
    case None{}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.push{g, as, d}, e, js), p), p, h)

def fork.is(s: Fl.Step, +p: Pa.Place, h: {Pa.Step.fork(s) == Some{p} : MP()}) -> Fork.is(s, p):
  match s:
    case Fl.Step.next{Fl.State{Fl.Code.push{+g, +as, +d}, +e, +js}}:
      fork.push(Fl.Atom.vals(e, as), g, as, d, e, js, p, {==}, h)
    case Fl.Step.next{Fl.State{Fl.Code.op{+x1, +x2}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.op{x1, x2}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.open{+x1, +x2}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.open{x1, x2}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.split{+x1, +x2, +x3}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.split{x1, x2, x3}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.unpair{+x1, +x2}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.unpair{x1, x2}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.pair{+x1, +x2, +x3}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.pair{x1, x2, x3}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.data{+x1, +x2}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.data{x1, x2}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.rfl{+x1, +x2}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.rfl{x1, x2}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.mat{+x1, +x2, +x3, +x4}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.mat{x1, x2, x3, x4}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.norm{+x1, +x2}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.norm{x1, x2}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.more{+x1, +x2, +x3}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.more{x1, x2, x3}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.arm{+x1, +x2, +x3, +x4, +x5, +x6}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.arm{x1, x2, x3, x4, x5, x6}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.num{+x1, +x2, +x3, +x4}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.num{x1, x2, x3, x4}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.test{+x1, +x2, +x3, +x4, +x5}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.test{x1, x2, x3, x4, x5}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.len{+x1, +x2, +x3}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.len{x1, x2, x3}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.at{+x1, +x2, +x3, +x4, +x5}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.at{x1, x2, x3, x4, x5}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.put{+x1, +x2, +x3, +x4, +x5, +x6}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.put{x1, x2, x3, x4, x5, x6}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.ret{+x1}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.ret{x1}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.eval{+x1}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.eval{x1}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.app{+x1, +x2, +x3}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.app{x1, x2, x3}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.apply{+x1, +x2, +x3}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.apply{x1, x2, x3}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.jump{+x1, +x2}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.jump{x1, x2}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.min{+x1, +x2}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.min{x1, x2}, e, js), p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.stuck{}, +e, +js}}:
      K.none.some(Pa.Place, Fork.is(Wa.St(Fl.Code.stuck{}, e, js), p), p, h)
    case Fl.Step.done{+v}:
      K.none.some(Pa.Place, Fork.is(Fl.Step.done{v}, p), p, h)
    case Fl.Step.stuck{}:
      K.none.some(Pa.Place, Fork.is(Fl.Step.stuck{}, p), p, h)
    case Fl.Step.wrong{}:
      K.none.some(Pa.Place, Fork.is(Fl.Step.wrong{}, p), p, h)

# A frame that the run pushes is Held, with its own values
def pushed.held(+kd: Bool, +d: Nat, +bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +fs: Ac.Fs(), h: Gets(kd, d, bs, f, vs, fs)) -> Held(kd, d, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}):
  (w, h1) = h
  (+y, l) = h1
  (y, (vs, (fs, ((Hs.hole.same([0n], y, vs, {==}), w), l))))

def late.gets(+kd: Bool, +d: Nat, +bs: M.Bs(), +s: Fl.Step, +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: Ac.Fs(), h: Late(bs, n, s, f, vs, fs), l: Live(kd, 1n+d, bs, s)) -> Held(kd, d, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}):
  (+as, (+c, (+u, (+js, (+q, +v))))) = h
  pushed.held(kd, d, bs, f, vs, List.append(&2, Fl.Frame, js, fs), gets(kd, d, bs, s, l, n, f, as, c, u, vs, List.append(&2, Fl.Frame, js, fs), q, v))

# the push of r, and then n more steps
def late.on.call(+bs: M.Bs(), +s: Fl.Step, +j: Nat, +n: Nat, +t: Fl.Step, +f: Nt.Fn, +vs: Fl.Val, +fs: Ac.Fs(), +e: {Fl.State.run(1n+j, bs, s) == t : Fl.Step}, h: Late(bs, n, t, f, vs, fs)) -> Late(bs, Nat.add(1n+j, n), s, f, vs, fs):
  (+as, (+c, (+u, (+js, (+q, +v))))) = h
  (as, (c, (u, (js, (Sh.run.then(1n+j, n, bs, s, t, Fl.Step.next{Fl.State{Fl.Code.push{f, as, c}, u, List.append(&2, Fl.Frame, js, fs)}}, e, q), v)))))

def child.held(+kd: Bool, +d: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +n: Nat, b: Nc.Beside, r: Nc.Beside, +s: Fl.Step, +fs: Ac.Fs(), +f2: Nt.Fn, +v2: Fl.Val, +y: Cc.Free(b), k: Wa.Like(b, r), h: Comes(bs, s, r, fs), l: Live(kd, 1n+d, bs, s), w: Forks(Fl.State.run(n, bs, Nc.Beside.start(b, Nc.Beside.values(b), Nil{})), f2, v2)) ->
  Held(kd, d, bs, Pa.Place{Fl.Frame{f2, v2}, [0n]}):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+c2, +u, +hs2, Fl.Frame{+g2, +ws}, +gs2, +js2}:
      (+ec, (_, (_, (_, (+a, _))))) = k
      (+j, (+as, (+q, +v))) = h
      +over = {Con{Fl.Frame{g2, ws}, List.append(&2, Fl.Frame, js2, fs)} : Ac.Fs()}
      late.gets(kd, d, bs, s, Nat.add(1n+j, n), f2, v2, over, late.on.call(bs, s, j, n, Wa.St(c2, u, over), f2, v2, over,
        Equal.trans(Fl.Step, Fl.State.run(1n+j, bs, s), Fl.State.step(bs, Fl.State{Fl.Code.push{g2, as, c2}, u, List.append(&2, Fl.Frame, js2, fs)}), Wa.St(c2, u, over), P.next.run(j, bs, s, Fl.Code.push{g2, as, c2}, u, List.append(&2, Fl.Frame, js2, fs), q), Re.push.on(bs, g2, as, c2, u, ws, List.append(&2, Fl.Frame, js2, fs), v)),
        (%ec : Late(bs, n, Wa.St(_, u, over), f2, v2, over); late(bs, ha, n, c, e, hs, y, u, a, Fl.Frame{g2, ws}, List.append(&2, Fl.Frame, js2, fs), f2, v2, w))), l)

def child.place(+kd: Bool, +d: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +n: Nat, +b: Nc.Beside, +y: Cc.Free(b), p: Pa.Place, w: Fork.is(Fl.State.run(n, bs, Nc.Beside.start(b, Nc.Beside.values(b), Nil{})), p), h: Met(kd, 1n+d, bs, b)) -> Held(kd, d, bs, p):
  match p:
    case Pa.Place{Fl.Frame{+f, +vs}, +gs}:
      (+z, w1) = w
      (+s, h1) = h
      (+r, h2) = h1
      (+fs, h3) = h2
      (a, l) = h3
      (k, c) = a
      %Equal.sym(Nc.Holes(), gs, [0n], z) : Held(kd, d, bs, Pa.Place{Fl.Frame{f, vs}, _})
      child.held(kd, d, bs, ha, n, b, r, s, fs, f, vs, y, k, c, l, w1)

# The turns
# ---------

# the turn that a path of a turn is in
def Start(+n: Nat, +t: Nat, +bs: M.Bs(), +k0: Maybe<&2, Fl.Val>, +i0: Tg.Bytes(), +rs: Bs(), +steps: Nat, +p: Pa.Place) -> Data:
  A.Ex(Maybe<&2, Fl.Val>, k => A.Ex(Tg.Bytes(), j => A.Ex(Bs(), us => A.Ex(Bs(), asked => K.P2(Sa.Turns.at(t, n, bs, k0, i0, rs, us, asked, k, j), {Pa.Step.fork(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == Some{p} : MP()})))))

def start.next(+m: Nat, +n: Nat, +bs: M.Bs(), +k0: Maybe<&2, Fl.Val>, +i0: Tg.Bytes(), +r: Tg.Bytes(), +rest: Bs(), +steps: Nat, +p: Pa.Place, +a: Tg.Bytes(), +f: Fl.Val, +q: {Fs.Flow.turn(n, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}, h: Start(n, m, bs, Some{f}, r, rest, steps, p)) -> Start(n, 1n+m, bs, k0, i0, Con{r, rest}, steps, p):
  (+k, (+j, (+us, (+asked, (w, e))))) = h
  (k, (j, (us, (Con{a, asked}, ((f, (q, w)), e)))))

def start.after(t: Fs.Turn, +m: Nat, +n: Nat, +bs: M.Bs(), +k0: Maybe<&2, Fl.Val>, +i0: Tg.Bytes(), +r: Tg.Bytes(), +rest: Bs(), +steps: Nat, +p: Pa.Place, +q: {Fs.Flow.turn(n, bs, k0, i0) == t : Fs.Turn},
  h: {Pa.Turn.after(t, next => Pa.Turn.fork(bs, n, m, steps, Some{next}, r, rest)) == Some{p} : MP()}, ih: @+f: Fl.Val -> {Pa.Turn.fork(bs, n, m, steps, Some{f}, r, rest) == Some{p} : MP()} -> Start(n, m, bs, Some{f}, r, rest, steps, p)) -> Start(n, 1n+m, bs, k0, i0, Con{r, rest}, steps, p):
  match t:
    case Fs.Turn.ask{+a, +f}:
      start.next(m, n, bs, k0, i0, r, rest, steps, p, a, f, q, ih(f)(h))
    case Fs.Turn.halt{+o}:
      K.none.some(Pa.Place, Start(n, 1n+m, bs, k0, i0, Con{r, rest}, steps, p), p, h)
    case Fs.Turn.none{}:
      K.none.some(Pa.Place, Start(n, 1n+m, bs, k0, i0, Con{r, rest}, steps, p), p, h)
    case Fs.Turn.wrong{}:
      K.none.some(Pa.Place, Start(n, 1n+m, bs, k0, i0, Con{r, rest}, steps, p), p, h)
    case Fs.Turn.more{}:
      K.none.some(Pa.Place, Start(n, 1n+m, bs, k0, i0, Con{r, rest}, steps, p), p, h)

def start.of(t: Nat, +n: Nat, +bs: M.Bs(), +k0: Maybe<&2, Fl.Val>, +i0: Tg.Bytes(), rs: Bs(), +steps: Nat, +p: Pa.Place, h: {Pa.Turn.fork(bs, n, t, steps, k0, i0, rs) == Some{p} : MP()}) -> Start(n, t, bs, k0, i0, rs, steps, p):
  match t rs:
    case 0n Nil{}:
      (k0, (i0, (Nil{}, (Nil{}, (({==}, ({==}, {==})), h)))))
    case 0n Con{+r, +rest}:
      (k0, (i0, (Con{r, rest}, (Nil{}, (({==}, ({==}, {==})), h)))))
    case 1n+(+m) Con{+r, +rest}:
      start.after(Fs.Flow.turn(n, bs, k0, i0), m, n, bs, k0, i0, r, rest, steps, p, {==}, h, +f => g => start.of(m, n, bs, Some{f}, r, rest, steps, p, g))
    case 1n+(+m) Nil{}:
      K.none.some(Pa.Place, Start(n, 1n+m, bs, k0, i0, Nil{}, steps, p), p, h)

# THE PREMISE: each turn that the run comes to is Live at its start
def Starts(+kd: Bool, +bs: M.Bs(), +i: Tg.Bytes(), +rs: Bs()) -> Type:
  @+t: Nat -> @+n: Nat -> @+us: Bs() -> @+asked: Bs() -> @+k: Maybe<&2, Fl.Val> -> @+j: Tg.Bytes() -> @+at: Sa.Turns.at(t, n, bs, None{}, i, rs, us, asked, k, j) -> @+d: Nat -> Live(kd, d, bs, Fl.Step.next{Fs.Turn.start(k, j)})

def turn.place(+kd: Bool, +d: Nat, +bs: M.Bs(), +s: Fl.Step, +n: Nat, p: Pa.Place, l: Live(kd, 1n+d, bs, s), w: Fork.is(Fl.State.run(n, bs, s), p)) -> Held(kd, d, bs, p):
  match p:
    case Pa.Place{Fl.Frame{+f, +vs}, +gs}:
      (+z, w1) = w
      (+as, (+c, (+u, (+js, (+q, +v))))) = w1
      %Equal.sym(Nc.Holes(), gs, [0n], z) : Held(kd, d, bs, Pa.Place{Fl.Frame{f, vs}, _})
      pushed.held(kd, d, bs, f, vs, js, gets(kd, d, bs, s, l, n, f, as, c, u, vs, js, q, v))

def turn.held(+kd: Bool, +d: Nat, +bs: M.Bs(), +i: Tg.Bytes(), +rs: Bs(), +n: Nat, +t: Nat, +steps: Nat, +p: Pa.Place, h: Start(n, t, bs, None{}, i, rs, steps, p), all: Starts(kd, bs, i, rs)) -> Held(kd, d, bs, p):
  (+k, (+j, (+us, (+asked, (+w, +e))))) = h
  turn.place(kd, d, bs, Fl.Step.next{Fs.Turn.start(k, j)}, steps, p, all(t)(n)(us)(asked)(k)(j)(w)(1n+d), fork.is(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, j)}), p, e))

# The path
# --------

def beside.met(q: MP(), +kd: Bool, +d: Nat, +k: Nat, +bs: M.Bs(), +b: Nc.Beside, +e: {Maybe.bind(&2, Pa.Place, Nc.Beside, q, x => Pa.Place.beside(k, bs, x)) == Some{b} : MB()}, ih: @+x: Pa.Place -> {q == Some{x} : MP()} -> Held(kd, 1n+d, bs, x)) -> Met(kd, 1n+d, bs, b):
  match q:
    case Some{Pa.Place{Fl.Frame{+f, +vs}, +gs}}:
      met(kd, d, k, bs, f, vs, gs, b, e, ih(Pa.Place{Fl.Frame{f, vs}, gs})({==}))
    case None{}:
      K.none.some(Nc.Beside, Met(kd, 1n+d, bs, b), b, e)

def beside.free(q: MP(), +k: Nat, +bs: M.Bs(), +b: Nc.Beside, +e: {Maybe.bind(&2, Pa.Place, Nc.Beside, q, x => Pa.Place.beside(k, bs, x)) == Some{b} : MB()}) -> Cc.Free(b):
  match q:
    case Some{Pa.Place{Fl.Frame{+f, +vs}, +gs}}:
      H.offer.free(1n+k, bs, f, vs, gs, Fl.Val.opq{}, b, Pp.exact.find(k, bs, Pp.Start(bs, Fl.Frame{f, vs}, Fl.Val.opq{}), gs, b, Pp.beside.exact(k, bs, Fl.Frame{f, vs}, gs, b, e)))
    case None{}:
      K.none.some(Nc.Beside, Cc.Free(b), b, e)

def child.path(m: MB(), +kd: Bool, +d: Nat, +k: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +steps: Nat, +q: MP(), +p: Pa.Place, +em: {Maybe.bind(&2, Pa.Place, Nc.Beside, q, x => Pa.Place.beside(k, bs, x)) == m : MB()}, +e: {Pa.Child.fork(bs, steps, m) == Some{p} : MP()},
  ih: @+x: Pa.Place -> {q == Some{x} : MP()} -> Held(kd, 1n+d, bs, x)) -> Held(kd, d, bs, p):
  match m:
    case Some{+b}:
      child.place(kd, d, bs, ha, steps, b, beside.free(q, k, bs, b, em), p, fork.is(Fl.State.run(steps, bs, Nc.Beside.start(b, Nc.Beside.values(b), Nil{})), p, e), beside.met(q, kd, d, k, bs, b, em, ih))
    case None{}:
      K.none.some(Pa.Place, Held(kd, d, bs, p), p, e)

def next.path(m: MB(), +kd: Bool, +d: Nat, +k: Nat, +bs: M.Bs(), +q: MP(), +p: Pa.Place, +em: {Maybe.bind(&2, Pa.Place, Nc.Beside, q, x => Pa.Place.beside(k, bs, x)) == m : MB()}, +e: {Pa.Next.fork(m) == Some{p} : MP()}, ih: @+x: Pa.Place -> {q == Some{x} : MP()} -> Held(kd, 1n+d, bs, x)) -> Held(kd, d, bs, p):
  match m:
    case Some{+b}:
      next.is(kd, d, bs, b, p, e, next.met(kd, d, bs, b, Pp.beside.fit(q, k, bs, b, em), beside.met(q, kd, d, k, bs, b, em, ih)))
    case None{}:
      K.none.some(Pa.Place, Held(kd, d, bs, p), p, e)

# FACT: each place of the run is Live, for all d
def path(x: Pa.Path, +kd: Bool, +d: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +i: Tg.Bytes(), +rs: Bs(), +p: Pa.Place, +e: {Pa.Path.fork(bs, x, i, rs) == Some{p} : MP()}, all: Starts(kd, bs, i, rs)) -> Held(kd, d, bs, p):
  match x:
    case Pa.Path.turn{+n, +t, +steps}:
      turn.held(kd, d, bs, i, rs, n, t, steps, p, start.of(t, n, bs, None{}, i, rs, steps, p, e), all)
    case Pa.Path.child{+y, +k, +steps}:
      child.path(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, y, i, rs), z => Pa.Place.beside(k, bs, z)), kd, d, k, bs, ha, steps, Pa.Path.fork(bs, y, i, rs), p, {==}, e, +z => q => path(y, kd, 1n+d, bs, ha, i, rs, z, q, all))
    case Pa.Path.next{+y, +k}:
      next.path(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, y, i, rs), z => Pa.Place.beside(k, bs, z)), kd, d, k, bs, Pa.Path.fork(bs, y, i, rs), p, {==}, e, +z => q => path(y, kd, 1n+d, bs, ha, i, rs, z, q, all))

def held.of(+bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), h: Held(False{}, 0n, bs, Pa.Place{Fl.Frame{f, vs}, gs})) -> Nh.Held(bs, f, vs, gs):
  (+y, h1) = h
  (+ws, h2) = h1
  (+fs, h3) = h2
  (h4, l) = h3
  (+s, _) = h4
  (y, (ws, (fs, (A.alike.of(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}, s), l))))

# FACT: so it is Held, as never_held.bend asks
def all(+bs: M.Bs(), +ha: V.Has.app(bs), +i: Tg.Bytes(), +rs: Bs(), h: Starts(False{}, bs, i, rs)) -> Nh.All(bs, i, rs):
  +x => +f => +vs => +gs => +e => held.of(bs, f, vs, gs, path(x, False{}, 0n, bs, ha, i, rs, Pa.Place{Fl.Frame{f, vs}, gs}, e, h))

# Never
# -----

def has.app(q: Fs.Prog) -> V.Has.app(Fs.Prog.blocks(q)):
  match q:
    case Fs.Prog{+st, +ps}:
      {==}

# FACT: so the helper is never wrong for a real offer
def never(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +u: Pa.Offer, r: Nv.Real(q, i, rs, u), h: Starts(False{}, Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat,
  w: {Nv.Helper.at(~limits, q, g, u, m) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  Nh.never(~limits, q, ok, ap, i, rs, u, r, all(Fs.Prog.blocks(q), has.app(q), i, rs, h), g, cut, m, w)

# What is left to prove: each turn of a program of a book is Live at its start. Never needs it without kd, and Kinds.law with it (kinds_live.bend)
def Turns.live(~limits: Cfg.Limits, +kd: Bool) -> Type:
  @+n: Nat -> @+ds: List<&2, Bk.Def> -> @+hs: List<&2, Nt.Home> -> @+q: Fs.Prog -> @+p: Tg.Bytes() -> @+read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> @+ok: Pr.Homes.are_ok(~limits, n, ds, hs) ->
    @+eq: {q == Pr.Book.prog(~limits, n, ds, hs) : Fs.Prog} -> @+apart: T(Ck.Apart(q)) -> @+fine: T(Fs.Prog.is_ok(q)) -> @+i: Tg.Bytes() -> @+rs: Bs() -> Starts(kd, Fs.Prog.blocks(q), i, rs)

# FACT: then Never holds, in its own text
def never.law(~limits: Cfg.Limits, h: Turns.live(~limits, False{})) -> Nv.Never(~limits):
  +n => +ds => +hs => +q => +p => +read => +ok => +eq => +apart => +fine => +i => +rs => +u => +real => +g => +cut => +m => w =>
    never(~limits, q, fine, apart, i, rs, u, real, h(n)(ds)(hs)(q)(p)(read)(ok)(eq)(apart)(fine)(i)(rs), g, cut, m, w)

# with the limits of the targets, so that the solver sees it
def wasm.never(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +u: Pa.Offer, r: Nv.Real(q, i, rs, u), h: Starts(False{}, Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat,
  w: {Nv.Helper.at(~Tune.limits(), q, g, u, m) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  never(~Tune.limits(), q, ok, ap, i, rs, u, r, h, g, cut, m, w)

def spirv.never(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +u: Pa.Offer, r: Nv.Real(q, i, rs, u), h: Starts(False{}, Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat,
  w: {Nv.Helper.at(~Tuns.limits(), q, g, u, m) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  never(~Tuns.limits(), q, ok, ap, i, rs, u, r, h, g, cut, m, w)

def wasm.never.law(h: Turns.live(~Tune.limits(), False{})) -> Nv.Never(~Tune.limits()):
  never.law(~Tune.limits(), h)

def spirv.never.law(h: Turns.live(~Tuns.limits(), False{})) -> Nv.Never(~Tuns.limits()):
  never.law(~Tuns.limits(), h)
