# Drive: where a block starts, K still runs
# =========================================
#
# The place of K at the start of a block (den.bend: Tpl.pos.if) is a state, or K is wrong
# there. So no block starts once K has ended.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./run_steps.bend as M
import ../../../Shared/proofs/split.bend as By

# the place m, if any, is a state, or K is wrong there
def Nx(m: Maybe<&2, Cd.Step>) -> Data:
  match m:
    case Some{+s}:
      R.True(Bool.or(M.k.is_next(s), R.Step.is_wrong(s)))
    case None{}:
      Unit

def map.nx(v: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Step, h: @+x: Cd.Val -> Nx(Some{f(x)})) -> Nx(D.Step.map(v, f)):
  match v:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def map2.nx(v: Maybe<&2, Cd.Val>, w: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val -> Cd.Step, h: @+x: Cd.Val -> @+y: Cd.Val -> Nx(Some{f(x, y)})) -> Nx(D.Step.map2(v, w, f)):
  match v w:
    case Some{+x} Some{+y}:
      h(x, y)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def call.nx(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Nx(Some{Cd.Step.call(d, vs, kf)}):
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
      {==}

def body.nx(b: Dr.Body, +kd: List<&2, Cd.Def>, +p: D.Rho(), +kf: List<&2, Cd.Frame>) -> Nx(D.Body.pos(b, kd, p, kf)):
  match b:
    case Dr.Body.fun{+f, +vs}:
      map2.nx(D.Syms.den(kd, p, vs), D.Rho.at(p, 0n), xs => x => Cd.Step.next{Cd.State{f, Cd.Val.snoc(xs, x), kf}}, xs => x => {==})
    case Dr.Body.pap{+k, +d, +l}:
      map2.nx(D.Sym.den(kd, p, l), D.Rho.at(p, 0n), xs => x => Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf),
        xs => x => call.nx(Cd.Def.find(kd, k), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf))
    case Dr.Body.args{+k, +l}:
      map.nx(D.Sym.den(kd, p, l), xs => Cd.Step.call(Cd.Def.find(kd, k), xs, kf), xs => call.nx(Cd.Def.find(kd, k), xs, kf))
    case Dr.Body.frs{Con{Dr.Fr{+f, +vs, _}, +fs}}:
      {\{Some: _ => \{Some: _ => \{Some: _ => {==}; \{None: Unit{}; \{}}}; \{None: _ => Unit{}; \{}}}; \{None: \{Some: _ => _ => Unit{}; \{None: _ => Unit{}; \{}}}; \{}}} : @v2: Maybe<&2, Cd.Val> -> @m2: Maybe<&2, List<&2, Cd.Frame>> -> @y2: Maybe<&2, Cd.Val> -> Nx(D.Frames.then(D.Frame.cons(f, v2, m2), gs4 => D.Step.map(y2, x3 => Cd.Step.ret(x3, gs4))))}(D.Syms.den(kd, p, vs), D.Frs.den(kd, p, fs, kf), D.Rho.at(p, 0n))
    case Dr.Body.frs{Nil{}}:
      Unit{}
    case Dr.Body.go{+c, +e, +fs, _}:
      By.maybe(List<&2, Cd.Frame>, D.Frs.den(kd, p, fs, kf), m => Nx(D.Frames.then(m, gs => D.Step.map(D.Syms.den(kd, p, e), xs => Cd.Step.next{Cd.State{c, xs, gs}}))), Unit{}, +gs2 => map.nx(D.Syms.den(kd, p, e), xs => Cd.Step.next{Cd.State{c, xs, gs2}}, xs => {==}))

# K is at the place st where the block starts, and it is not wrong there: it goes on
def pos.next(+l: D.Fit, +t: Dr.Tpl, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +st: Cd.Step, e: {D.Tpl.pos.if(l, t, E, env, kf) == Some{st} : Maybe<&2, Cd.Step>}, f: {R.Step.is_wrong(st) == False{} : Bool}) -> R.True(M.k.is_next(st)):
  {\{True: _ => h2 => e2 => {==}; \{False: \{True: h2 => e2 => K.ft(R.True(False{}), e2); \{False: h2 => e2 => h2; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @h2: R.True(Bool.or(a2, b2)) -> @e2: {b2 == False{} : Bool} -> R.True(a2)}(M.k.is_next(st), R.Step.is_wrong(st), (%e : Nx(_); {\{Dr.Tpl: +w => +b => +t2 => _ => By.maybe(Cd.Val, D.Val.den(E, env), ys => Nx(D.Tpl.pos.of(ys, D.Fit.start(l, w), b, t2, D.Env.defs(E), env, kf)), Unit{}, +xs => By.bool(Bool.and(D.Vals.fit(D.Fit.start(l, w), xs), D.Tab.fits(False{}, t2, env)), ok => Nx(D.Step.when(ok, u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t2, D.Rho.of(xs)), kf))), body.nx(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t2, D.Rho.of(xs)), kf), Unit{})); \{}} : @t3: Dr.Tpl -> Nx(D.Tpl.pos.if(l, t3, E, env, kf))}(t)), f)
