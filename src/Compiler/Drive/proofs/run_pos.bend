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
import ./run_steps.bend as M
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# the place m, if any, is a state, or K is wrong there
def Nx(m: Maybe<&2, Cd.Step>) -> Data:
  match m:
    case Some{+s}:
      K1.Yes(Bool.or(M.k.is_next(s), R.Step.is_wrong(s)))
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
    case _ None{}:
      Unit{}
    case None{} Some{_}:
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
      map2.nx(D.Syms.den(kd, p, vs), D.Rho.at(p, 0n), xs => x => Te.next.snoc(f, xs, x, kf), xs => x => {==})
    case Dr.Body.pap{+k, +d, +l}:
      map2.nx(D.Sym.den(kd, p, l), D.Rho.at(p, 0n), xs => x => Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(xs, Te.con.lab(d, x)), kf),
        xs => x => call.nx(Cd.Def.find(kd, k), Cd.Val.append(xs, Te.con.lab(d, x)), kf))
    case Dr.Body.args{+k, +l}:
      map.nx(D.Sym.den(kd, p, l), xs => Cd.Step.call(Cd.Def.find(kd, k), xs, kf), xs => call.nx(Cd.Def.find(kd, k), xs, kf))
    case Dr.Body.frs{Con{Dr.Fr{+f, +vs, _}, +fs}}:
      {\{Some: _ => \{Some: _ => \{Some: _ => {==}; \{None: Unit{}; \{}}}; \{None: _ => Unit{}; \{}}}; \{None: \{Some: _ => _ => Unit{}; \{None: _ => Unit{}; \{}}}; \{}}} : @v2: Maybe<&2, Cd.Val> -> @m2: Maybe<&2, List<&2, Cd.Frame>> -> @y2: Maybe<&2, Cd.Val> -> Nx(D.Frames.then(D.Frame.cons(f, v2, m2), gs4 => D.Step.map(y2, x3 => Cd.Step.ret(x3, gs4))))}(D.Syms.den(kd, p, vs), D.Frs.den(kd, p, fs, kf), D.Rho.at(p, 0n))
    case Dr.Body.frs{Nil{}}:
      Unit{}
    case Dr.Body.go{+c, +e, +fs, _}:
      By.maybe(List<&2, Cd.Frame>, D.Frs.den(kd, p, fs, kf), m => Nx(D.Frames.then(m, gs => D.Step.map(D.Syms.den(kd, p, e), xs => Te.next.State(c, xs, gs)))), Unit{}, gs2 => map.nx(D.Syms.den(kd, p, e), xs => Te.next.State(c, xs, gs2), xs => {==}))
