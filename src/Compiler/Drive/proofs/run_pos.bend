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

def then.nx(m: Maybe<&2, List<&2, Cd.Frame>>, -f: List<&2, Cd.Frame> -> Maybe<&2, Cd.Step>, h: @+gs: List<&2, Cd.Frame> -> Nx(f(gs))) -> Nx(D.Frames.then(m, f)):
  match m:
    case Some{+gs}:
      h(gs)
    case None{}:
      Unit{}

def call.nx(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Nx(Some{Cd.Step.call(d, vs, kf)}):
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
      {==}

# a value for a frame
def cons.nx(-f: Cd.Code, v: Maybe<&2, Cd.Val>, m: Maybe<&2, List<&2, Cd.Frame>>, y: Maybe<&2, Cd.Val>) -> Nx(D.Frames.then(D.Frame.cons(f, v, m), gs => D.Step.map(y, x => Cd.Step.ret(x, gs)))):
  match v m y:
    case Some{_} Some{_} Some{_}:
      {==}
    case Some{_} Some{_} None{}:
      Unit{}
    case Some{_} None{} _:
      Unit{}
    case None{} Some{_} _:
      Unit{}
    case None{} None{} _:
      Unit{}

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
      cons.nx(f, D.Syms.den(kd, p, vs), D.Frs.den(kd, p, fs, kf), D.Rho.at(p, 0n))
    case Dr.Body.frs{Nil{}}:
      Unit{}
    case Dr.Body.go{+c, +e, +fs, _}:
      then.nx(D.Frs.den(kd, p, fs, kf), gs => D.Step.map(D.Syms.den(kd, p, e), xs => Cd.Step.next{Cd.State{c, xs, gs}}), gs => map.nx(D.Syms.den(kd, p, e), xs => Cd.Step.next{Cd.State{c, xs, gs}}, xs => {==}))

def when.nx(ok: Bool, -v: Unit -> Maybe<&2, Cd.Step>, h: Nx(v(Unit{}))) -> Nx(D.Step.when(ok, v)):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def fine.next(a: Bool, b: Bool, h: R.True(Bool.or(a, b)), e: {b == False{} : Bool}) -> R.True(a):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      K.ft(R.True(False{}), e)
    case False{} False{}:
      h

def pos.of.nx(ys: Maybe<&2, Cd.Val>, +l: D.Fit, +b: Dr.Body, +t: Dr.Tab, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: List<&2, Cd.Frame>) -> Nx(D.Tpl.pos.of(ys, l, b, t, kd, env, kf)):
  match ys:
    case Some{+xs}:
      when.nx(Bool.and(D.Vals.fit(l, xs), D.Tab.fits(False{}, t, env)), u => D.Body.pos(b, kd, D.Tab.eval(kd, t, D.Rho.of(xs)), kf), body.nx(b, kd, D.Tab.eval(kd, t, D.Rho.of(xs)), kf))
    case None{}:
      Unit{}

def pos.nx(+l: D.Fit, t: Dr.Tpl, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>) -> Nx(D.Tpl.pos.if(l, t, E, env, kf)):
  match t:
    case Dr.Tpl{+w, +b, +t2, _}:
      pos.of.nx(D.Val.den(E, env), D.Fit.start(l, w), b, t2, D.Env.defs(E), env, kf)

# K is at the place st where the block starts, and it is not wrong there: it goes on
def pos.next(+l: D.Fit, +t: Dr.Tpl, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +st: Cd.Step, e: {D.Tpl.pos.if(l, t, E, env, kf) == Some{st} : Maybe<&2, Cd.Step>}, f: {R.Step.is_wrong(st) == False{} : Bool}) -> R.True(M.k.is_next(st)):
  fine.next(M.k.is_next(st), R.Step.is_wrong(st), (%e : Nx(_); pos.nx(l, t, E, env, kf)), f)
