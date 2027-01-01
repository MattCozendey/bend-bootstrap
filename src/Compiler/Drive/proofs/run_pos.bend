# Drive: where a block starts, K still runs
# =========================================
#
# The place of K at the start of a block (den.bend: Tpl.pos.if) is a state, or K is wrong
# there. So no block starts once K has ended. The state has the frames of the block.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./run_steps.bend as M
import ./run_kit.bend as Kt

# the step s is a state on the frames kf or on more, or K is wrong
def Nx.step(s: Cd.Step, -kf: List<&2, Cd.Frame>) -> Data:
  match s:
    case Cd.Step.next{Cd.State{_, _, +gs}}:
      Kt.On(gs, kf)
    case Cd.Step.wrong{}:
      Unit
    case Cd.Step.done{_}:
      {False{} == True{} : Bool}
    case Cd.Step.stuck{}:
      {False{} == True{} : Bool}

# the place m, if any, is a state, or K is wrong there
def Nx(m: Maybe<&2, Cd.Step>, -kf: List<&2, Cd.Frame>) -> Data:
  match m:
    case Some{+s}:
      Nx.step(s, kf)
    case None{}:
      Unit

def map.nx(v: Maybe<&2, Cd.Val>, -kf: List<&2, Cd.Frame>, -f: Cd.Val -> Cd.Step, h: @+x: Cd.Val -> Nx(Some{f(x)}, kf)) -> Nx(D.Step.map(v, f), kf):
  match v:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def map2.nx(v: Maybe<&2, Cd.Val>, w: Maybe<&2, Cd.Val>, -kf: List<&2, Cd.Frame>, -f: Cd.Val -> Cd.Val -> Cd.Step, h: @+x: Cd.Val -> @+y: Cd.Val -> Nx(Some{f(x, y)}, kf)) -> Nx(D.Step.map2(v, w, f), kf):
  match v w:
    case Some{+x} Some{+y}:
      h(x, y)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

# the frames m, if any, are kf or more
def Fx(m: Maybe<&2, List<&2, Cd.Frame>>, -kf: List<&2, Cd.Frame>) -> Data:
  match m:
    case Some{+gs}:
      Kt.On(gs, kf)
    case None{}:
      Unit

def fx.cons(+f: Cd.Code, v: Maybe<&2, Cd.Val>, m: Maybe<&2, List<&2, Cd.Frame>>, -kf: List<&2, Cd.Frame>, h: Fx(m, kf)) -> Fx(D.Frame.cons(f, v, m), kf):
  match v m h:
    case Some{+xs} Some{+gs} Tuple{+top, e}:
      (Con{Cd.Frame{f, xs}, top}, Equal.cong(List<&2, Cd.Frame>, List<&2, Cd.Frame>, z => Con{Cd.Frame{f, xs}, z}, gs, List.append(&2, Cd.Frame, top, kf), e))
    case Some{_} None{} _:
      Unit{}
    case None{} Some{_} _:
      Unit{}
    case None{} None{} _:
      Unit{}

def frs.fx(fs: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +p: D.Rho(), +kf: List<&2, Cd.Frame>) -> Fx(D.Frs.den(kd, p, fs, kf), kf):
  match fs:
    case Nil{}:
      (Nil{}, {==})
    case Con{Dr.Fr{+f, +vs, _}, +rest}:
      fx.cons(f, D.Syms.den(kd, p, vs), D.Frs.den(kd, p, rest, kf), kf, frs.fx(rest, kd, p, kf))

def then.nx(m: Maybe<&2, List<&2, Cd.Frame>>, -kf: List<&2, Cd.Frame>, -f: List<&2, Cd.Frame> -> Maybe<&2, Cd.Step>, g: Fx(m, kf), h: @+gs: List<&2, Cd.Frame> -> @+o: Kt.On(gs, kf) -> Nx(f(gs), kf)) -> Nx(D.Frames.then(m, f), kf):
  match m:
    case Some{+gs}:
      h(gs)(g)
    case None{}:
      Unit{}

def call.nx(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Nx(Some{Cd.Step.call(d, vs, kf)}, kf):
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      (Nil{}, {==})
    case Some{Cd.Def.run{_, _}}:
      Unit{}
    case None{}:
      Unit{}

# a value for a frame
def cons.nx(-f: Cd.Code, v: Maybe<&2, Cd.Val>, m: Maybe<&2, List<&2, Cd.Frame>>, y: Maybe<&2, Cd.Val>, -kf: List<&2, Cd.Frame>, h: Fx(m, kf)) -> Nx(D.Frames.then(D.Frame.cons(f, v, m), gs => D.Step.map(y, x => Cd.Step.ret(x, gs))), kf):
  match v m y:
    case Some{_} Some{_} Some{_}:
      h
    case Some{_} Some{_} None{}:
      Unit{}
    case Some{_} None{} _:
      Unit{}
    case None{} Some{_} _:
      Unit{}
    case None{} None{} _:
      Unit{}

def body.nx(b: Dr.Body, +kd: List<&2, Cd.Def>, +p: D.Rho(), +kf: List<&2, Cd.Frame>) -> Nx(D.Body.pos(b, kd, p, kf), kf):
  match b:
    case Dr.Body.fun{+f, +vs}:
      map2.nx(D.Syms.den(kd, p, vs), D.Rho.at(p, 0n), kf, xs => x => Cd.Step.next{Cd.State{f, Cd.Val.snoc(xs, x), kf}}, xs => x => (Nil{}, {==}))
    case Dr.Body.pap{+k, +d, +l}:
      map2.nx(D.Sym.den(kd, p, l), D.Rho.at(p, 0n), kf, xs => x => Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf),
        xs => x => call.nx(Cd.Def.find(kd, k), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf))
    case Dr.Body.args{+k, +l}:
      map.nx(D.Sym.den(kd, p, l), kf, xs => Cd.Step.call(Cd.Def.find(kd, k), xs, kf), xs => call.nx(Cd.Def.find(kd, k), xs, kf))
    case Dr.Body.frs{Con{Dr.Fr{+f, +vs, _}, +fs}}:
      cons.nx(f, D.Syms.den(kd, p, vs), D.Frs.den(kd, p, fs, kf), D.Rho.at(p, 0n), kf, frs.fx(fs, kd, p, kf))
    case Dr.Body.frs{Nil{}}:
      Unit{}
    case Dr.Body.go{+c, +e, +fs, _}:
      then.nx(D.Frs.den(kd, p, fs, kf), kf, gs => D.Step.map(D.Syms.den(kd, p, e), xs => Cd.Step.next{Cd.State{c, xs, gs}}), frs.fx(fs, kd, p, kf), gs => o => map.nx(D.Syms.den(kd, p, e), kf, xs => Cd.Step.next{Cd.State{c, xs, gs}}, xs => o))

def when.nx(ok: Bool, -v: Unit -> Maybe<&2, Cd.Step>, -kf: List<&2, Cd.Frame>, h: Nx(v(Unit{}), kf)) -> Nx(D.Step.when(ok, v), kf):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def pos.of.nx(ys: Maybe<&2, Cd.Val>, +l: D.Fit, +b: Dr.Body, +t: Dr.Tab, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: List<&2, Cd.Frame>) -> Nx(D.Tpl.pos.of(ys, l, b, t, kd, env, kf), kf):
  match ys:
    case Some{+xs}:
      when.nx(Bool.and(D.Vals.fit(l, xs), D.Tab.fits(False{}, t, env)), u => D.Body.pos(b, kd, D.Tab.eval(kd, t, D.Rho.of(xs)), kf), kf, body.nx(b, kd, D.Tab.eval(kd, t, D.Rho.of(xs)), kf))
    case None{}:
      Unit{}

def pos.nx(+l: D.Fit, t: Dr.Tpl, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>) -> Nx(D.Tpl.pos.if(l, t, E, env, kf), kf):
  match t:
    case Dr.Tpl{+w, +b, +t2, _}:
      pos.of.nx(D.Val.den(E, env), D.Fit.start(l, w), b, t2, D.Env.defs(E), env, kf)

def step.next(s: Cd.Step, -kf: List<&2, Cd.Frame>, h: Nx.step(s, kf), f: {R.Step.is_wrong(s) == False{} : Bool}) -> R.True(M.k.is_next(s)):
  match s:
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.wrong{}:
      K.ft(R.True(False{}), f)
    case Cd.Step.done{_}:
      h
    case Cd.Step.stuck{}:
      h

# K is at the place st where the block starts, and it is not wrong there: it goes on
def pos.next(+l: D.Fit, +t: Dr.Tpl, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +st: Cd.Step, e: {D.Tpl.pos.if(l, t, E, env, kf) == Some{st} : Maybe<&2, Cd.Step>}, f: {R.Step.is_wrong(st) == False{} : Bool}) -> R.True(M.k.is_next(st)):
  step.next(st, kf, (%e : Nx(_, kf); pos.nx(l, t, E, env, kf)), f)

def step.made(s: Cd.Step, +x: R.Cx, +n: Nat, +kf: List<&2, Cd.Frame>, e: {R.Cx.at(x, n) == s : Cd.Step}, h: Nx.step(s, kf), f: {R.Step.is_wrong(s) == False{} : Bool}) -> R.Made(x, kf):
  match s h:
    case Cd.Step.next{Cd.State{+c, +xs, +gs}} Tuple{+top, o}:
      Kt.made.up(x, top, kf, (%o : R.Made(x, _); Kt.made.now(x, n, c, xs, gs, e)))
    case Cd.Step.wrong{} _:
      K.ft(R.Made(x, kf), f)
    case Cd.Step.done{_} +k:
      K.ff(R.Made(x, kf), k)
    case Cd.Step.stuck{} +k:
      K.ff(R.Made(x, kf), k)

# K has the frames kf of a block where the block starts
def pos.made(+l: D.Fit, +t: Dr.Tpl, +x: R.Cx, +n: Nat, +env: Fl.Val, +kf: List<&2, Cd.Frame>, a: R.At(x, n, D.Tpl.pos.if(l, t, R.Cx.env(x), env, kf)), f: R.Fine(x, n)) -> R.Made(x, kf):
  step.made(R.Cx.at(x, n), x, n, kf, {==}, (%a : Nx(_, kf); pos.nx(l, t, R.Cx.env(x), env, kf)), f)
