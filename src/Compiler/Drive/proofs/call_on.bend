# Calls: a run of K above other frames
# ====================================
#
# K looks into no frame before it gives a value to it. So a run with no frames below
# it is a run on any frames kf, up to its end. And its last block ends with the value
# that the run gives: there K holds this value and kf (gets.on).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/lin.bend as Li
import ../../Naive/proofs/size.bend as Sz

def on(fs: List<&2, Cd.Frame>, kf: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  List.append(&2, Cd.Frame, fs, kf)

# the step s, with the frames kf below its own
def Step.on(s: Cd.Step, kf: List<&2, Cd.Frame>) -> Cd.Step:
  match s:
    case Cd.Step.next{Cd.State{c, e, fs}}:
      Cd.Step.next{Cd.State{c, e, on(fs, kf)}}
    case Cd.Step.done{v}:
      Cd.Step.ret(v, kf)
    case Cd.Step.stuck{}:
      Cd.Step.stuck{}
    case Cd.Step.wrong{}:
      Cd.Step.wrong{}

# Steps
# -----

def ret.on(+v: Cd.Val, fs: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>) -> {Cd.Step.ret(v, on(fs, kf)) == Step.on(Cd.Step.ret(v, fs), kf) : Cd.Step}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{_, _}, _}:
      {==}

def with.on(m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Step, -g: Cd.Val -> Cd.Step, -kf: List<&2, Cd.Frame>, h: @+x: Cd.Val -> {f(x) == Step.on(g(x), kf) : Cd.Step}) -> {Cd.Step.with(m, f) == Step.on(Cd.Step.with(m, g), kf) : Cd.Step}:
  match m:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def with2.on(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val -> Cd.Step, -g: Cd.Val -> Cd.Val -> Cd.Step, -kf: List<&2, Cd.Frame>, h: @+x: Cd.Val -> @+y: Cd.Val -> {f(x, y) == Step.on(g(x, y), kf) : Cd.Step}) ->
  {Cd.Step.with2(m, n, f) == Step.on(Cd.Step.with2(m, n, g), kf) : Cd.Step}:
  match m n:
    case Some{+x} Some{+y}:
      h(x, y)
    case Some{+x} None{}:
      {==}
    case None{} _:
      {==}

def if.on(ok: Bool, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.if(ok, Cd.State{c, e, on(fs, kf)}) == Step.on(Cd.Step.if(ok, Cd.State{c, e, fs}), kf) : Cd.Step}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def lit.on(v: Cd.Val, +fs: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>) -> {Cd.Step.lit(v, on(fs, kf)) == Step.on(Cd.Step.lit(v, fs), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{+k}:
      ret.on(Cd.Val.lab{k}, fs, kf)
    case Cd.Val.rfl{}:
      ret.on(Cd.Val.rfl{}, fs, kf)
    case Cd.Val.opq{}:
      ret.on(Cd.Val.opq{}, fs, kf)
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{+d, +f, +vs}:
      ret.on(Cd.Val.fun{d, f, vs}, fs, kf)
    case Cd.Val.pap{+k, +d, +vs}:
      ret.on(Cd.Val.pap{k, d, vs}, fs, kf)
    case Cd.Val.exp{+f, +vs}:
      ret.on(Cd.Val.exp{f, vs}, fs, kf)
    case Cd.Val.nil{}:
      ret.on(Cd.Val.nil{}, fs, kf)
    case Cd.Val.con{+a, +b}:
      ret.on(Cd.Val.con{a, b}, fs, kf)

def tup.on(dead: Bool, -q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.eval.tup(dead, q, a, b, on(fs, kf)) == Step.on(Cd.Step.eval.tup(dead, q, a, b, fs), kf) : Cd.Step}:
  match dead:
    case True{}:
      {==}
    case False{}:
      {==}

def eval.on(v: Cd.Val, +fs: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>) -> {Cd.Step.eval(v, on(fs, kf)) == Step.on(Cd.Step.eval(v, fs), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{+k}:
      ret.on(Cd.Val.lab{k}, fs, kf)
    case Cd.Val.rfl{}:
      ret.on(Cd.Val.rfl{}, fs, kf)
    case Cd.Val.opq{}:
      ret.on(Cd.Val.opq{}, fs, kf)
    case Cd.Val.tup{+q, a, b}:
      tup.on(Cd.Quan.is_dead(q), q, a, b, fs, kf)
    case Cd.Val.fun{+d, +f, +vs}:
      ret.on(Cd.Val.fun{d, f, vs}, fs, kf)
    case Cd.Val.pap{+k, +d, +vs}:
      ret.on(Cd.Val.pap{k, d, vs}, fs, kf)
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      ret.on(Cd.Val.nil{}, fs, kf)
    case Cd.Val.con{+a, +b}:
      ret.on(Cd.Val.con{a, b}, fs, kf)

def jump.on(d: Maybe<&2, Cd.Def>, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.jump(d, on(fs, kf)) == Step.on(Cd.Step.jump(d, fs), kf) : Cd.Step}:
  match d:
    case Some{Cd.Def.run{_, _}}:
      {==}
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case None{}:
      {==}

def call.on(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.call(d, vs, on(fs, kf)) == Step.on(Cd.Step.call(d, vs, fs), kf) : Cd.Step}:
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
      {==}

def pap.on(ok: Bool, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, -vs: Cd.Val, -d: Bool, -x: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.app.pap(ok, kd, k, vs, d, x, on(fs, kf)) == Step.on(Cd.Step.app.pap(ok, kd, k, vs, d, x, fs), kf) : Cd.Step}:
  match ok:
    case True{}:
      call.on(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs, kf)
    case False{}:
      {==}

def app.on(+kd: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, -x: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.app(kd, d, f, x, on(fs, kf)) == Step.on(Cd.Step.app(kd, d, f, x, fs), kf) : Cd.Step}:
  match f:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{d2, g, vs}:
      if.on(Cd.Bool.is_eq(d, d2), g, Cd.Val.snoc(vs, x), fs, kf)
    case Cd.Val.pap{+k, d2, vs}:
      pap.on(Cd.Bool.is_eq(d, d2), kd, k, vs, d, x, fs, kf)
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def rest.on(-t: Bool, xs: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {on(Cd.Step.apply.rest(t, xs, fs), kf) == Cd.Step.apply.rest(t, xs, on(fs, kf)) : List<&2, Cd.Frame>}:
  match xs:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def apply.if.on(dead: Bool, t: Bool, +kd: List<&2, Cd.Def>, f: Cd.Val, -x: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.apply.if(kd, dead, t, f, x, on(fs, kf)) == Step.on(Cd.Step.apply.if(kd, dead, t, f, x, fs), kf) : Cd.Step}:
  match dead t:
    case True{} _:
      app.on(kd, True{}, f, x, fs, kf)
    case False{} False{}:
      app.on(kd, False{}, f, x, fs, kf)
    case False{} True{}:
      {==}

def apply.arg.on(+q: List<&2, Word(8n)>, p: Cd.Val, +t: Bool, +kd: List<&2, Cd.Def>, f: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.apply(kd, t, f, Cd.Val.con{Cd.Val.lab{q}, p}, on(fs, kf)) == Step.on(Cd.Step.apply(kd, t, f, Cd.Val.con{Cd.Val.lab{q}, p}, fs), kf) : Cd.Step}:
  match p:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{x, +rest}:
      %rest.on(t, rest, fs, kf) : {Cd.Step.apply.if(kd, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, _) == Step.on(Cd.Step.apply(kd, t, f, Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{x, rest}}, fs), kf) : Cd.Step}
      apply.if.on(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, kd, f, x, Cd.Step.apply.rest(t, rest, fs), kf)

def apply.con.on(a: Cd.Val, +p: Cd.Val, +t: Bool, +kd: List<&2, Cd.Def>, f: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.apply(kd, t, f, Cd.Val.con{a, p}, on(fs, kf)) == Step.on(Cd.Step.apply(kd, t, f, Cd.Val.con{a, p}, fs), kf) : Cd.Step}:
  match a:
    case Cd.Val.lab{+q}:
      apply.arg.on(q, p, t, kd, f, fs, kf)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def apply.on(xs: Cd.Val, +t: Bool, +kd: List<&2, Cd.Def>, +f: Cd.Val, +fs: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>) -> {Cd.Step.apply(kd, t, f, xs, on(fs, kf)) == Step.on(Cd.Step.apply(kd, t, f, xs, fs), kf) : Cd.Step}:
  match xs:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      ret.on(f, fs, kf)
    case Cd.Val.con{a, +p}:
      apply.con.on(a, p, t, kd, f, fs, kf)

def more.on(v: Cd.Val, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.more(v, h, m, e, on(fs, kf)) == Step.on(Cd.Step.more(v, h, m, e, fs), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def open.on(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.open(v, c, e, on(fs, kf)) == Step.on(Cd.Step.open(v, c, e, fs), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def split.on(v: Cd.Val, +d: Bool, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.split(d, v, c, e, on(fs, kf)) == Step.on(Cd.Step.split(d, v, c, e, fs), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{q, a, b}:
      if.on(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), c, Cd.Val.snoc(Cd.Val.snoc(e, a), b), fs, kf)
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def unpair.on(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.unpair(v, c, e, on(fs, kf)) == Step.on(Cd.Step.unpair(v, c, e, fs), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def pick.on(hit: Bool, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.pick(hit, h, m, e, on(fs, kf)) == Step.on(Cd.Step.pick(hit, h, m, e, fs), kf) : Cd.Step}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def mat.on(v: Cd.Val, +k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.mat(v, k, h, m, e, on(fs, kf)) == Step.on(Cd.Step.mat(v, k, h, m, e, fs), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{j}:
      pick.on(Sd.Name.is_eq(j, k), h, m, e, fs, kf)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def hit.on(vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.case.hit(vs, h, e, on(fs, kf)) == Step.on(Cd.Step.case.hit(vs, h, e, fs), kf) : Cd.Step}:
  match vs:
    case Some{_}:
      {==}
    case None{}:
      {==}

def case.if.on(hit: Bool, vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.case.if(hit, vs, h, m, e, on(fs, kf)) == Step.on(Cd.Step.case.if(hit, vs, h, m, e, fs), kf) : Cd.Step}:
  match hit:
    case True{}:
      hit.on(vs, h, e, fs, kf)
    case False{}:
      {==}

def ctor.on(q: Bk.Quan, a: Cd.Val, +b: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) ->
  {Cd.Step.case(Cd.Val.tup{q, a, b}, k, n, h, m, e, on(fs, kf)) == Step.on(Cd.Step.case(Cd.Val.tup{q, a, b}, k, n, h, m, e, fs), kf) : Cd.Step}:
  match q a:
    case Bk.Quan.Q0{} Cd.Val.lab{_}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.con{_, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.lab{j}:
      case.if.on(Sd.Name.is_eq(j, k), Cd.Val.fields(n, b), h, m, e, fs, kf)
    case Bk.Quan.Q1{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.con{_, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.lab{j}:
      case.if.on(Sd.Name.is_eq(j, k), Cd.Val.fields(n, b), h, m, e, fs, kf)
    case Bk.Quan.Q2{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.con{_, _}:
      {==}

def case.on(v: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) ->
  {Cd.Step.case(v, k, n, h, m, e, on(fs, kf)) == Step.on(Cd.Step.case(v, k, n, h, m, e, fs), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{q, a, +b}:
      ctor.on(q, a, b, k, n, h, m, e, fs, kf)
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def rfl.on(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.rfl(v, Cd.State{c, e, on(fs, kf)}) == Step.on(Cd.Step.rfl(v, Cd.State{c, e, fs}), kf) : Cd.Step}:
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def min.of.on(m: Maybe<Bk.Term>, +fs: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>) -> {Cd.Step.min.of(m, on(fs, kf)) == Step.on(Cd.Step.min.of(m, fs), kf) : Cd.Step}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Term.Var{_}}:
      {==}
    case Some{Bk.Term.Ref{_}}:
      {==}
    case Some{Bk.Term.Ann{_, _}}:
      {==}
    case Some{Bk.Term.Let{_, _, _}}:
      {==}
    case Some{Bk.Term.Typ{_}}:
      {==}
    case Some{Bk.Term.Min{_, _}}:
      {==}
    case Some{Bk.Term.All{_, _, _}}:
      {==}
    case Some{Bk.Term.Lam{_, _}}:
      {==}
    case Some{Bk.Term.App{_, _, _}}:
      {==}
    case Some{Bk.Term.Sig{_, _, _}}:
      {==}
    case Some{Bk.Term.Tup{_, _, _}}:
      {==}
    case Some{Bk.Term.Prj{_}}:
      {==}
    case Some{Bk.Term.Enu{_}}:
      {==}
    case Some{Bk.Term.Lab{+k}}:
      ret.on(Cd.Val.lab{k}, fs, kf)
    case Some{Bk.Term.Mat{_, _, _}}:
      {==}
    case Some{Bk.Term.Efq{}}:
      {==}
    case Some{Bk.Term.Eql{_, _, _}}:
      {==}
    case Some{Bk.Term.Rfl{}}:
      {==}
    case Some{Bk.Term.Rwt{_, _, _}}:
      {==}

def min.on(a: Cd.Val, b: Cd.Val, +fs: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>) -> {Cd.Step.min(a, b, on(fs, kf)) == Step.on(Cd.Step.min(a, b, fs), kf) : Cd.Step}:
  match a b:
    case Cd.Val.lab{i} Cd.Val.lab{j}:
      min.of.on(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), fs, kf)
    case Cd.Val.lab{_} Cd.Val.rfl{}:
      {==}
    case Cd.Val.lab{_} Cd.Val.opq{}:
      {==}
    case Cd.Val.lab{_} Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_} Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.lab{_} Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.lab{_} Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.lab{_} Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_} Cd.Val.con{_, _}:
      {==}
    case Cd.Val.rfl{} _:
      {==}
    case Cd.Val.opq{} _:
      {==}
    case Cd.Val.tup{_, _, _} _:
      {==}
    case Cd.Val.fun{_, _, _} _:
      {==}
    case Cd.Val.pap{_, _, _} _:
      {==}
    case Cd.Val.exp{_, _} _:
      {==}
    case Cd.Val.nil{} _:
      {==}
    case Cd.Val.con{_, _} _:
      {==}

# one step
def step.on(c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>) -> {Cd.State.step(kd, Cd.State{c, e, on(fs, kf)}) == Step.on(Cd.State.step(kd, Cd.State{c, e, fs}), kf) : Cd.Step}:
  match c:
    case Cd.Code.ret{+a}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.ret(v, on(fs, kf)), v => Cd.Step.ret(v, fs), kf, +v => ret.on(v, fs, kf))
    case Cd.Code.lit{+v}:
      lit.on(v, fs, kf)
    case Cd.Code.eval{+a}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.eval(v, on(fs, kf)), v => Cd.Step.eval(v, fs), kf, +v => eval.on(v, fs, kf))
    case Cd.Code.app{+d, +f, +x}:
      with2.on(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, x), g => y => Cd.Step.app(kd, d, g, y, on(fs, kf)), g => y => Cd.Step.app(kd, d, g, y, fs), kf, +g => +y => app.on(kd, d, g, y, fs, kf))
    case Cd.Code.apply{+t, +f, +p}:
      with2.on(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, p), g => xs => Cd.Step.apply(kd, t, g, xs, on(fs, kf)), g => xs => Cd.Step.apply(kd, t, g, xs, fs), kf, +g => +xs => apply.on(xs, t, kd, g, fs, kf))
    case Cd.Code.call{+k, +as}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.call(Cd.Def.find(kd, k), v, on(fs, kf)), v => Cd.Step.call(Cd.Def.find(kd, k), v, fs), kf, +v => call.on(Cd.Def.find(kd, k), v, fs, kf))
    case Cd.Code.jump{+k}:
      jump.on(Cd.Def.find(kd, k), fs, kf)
    case Cd.Code.push{+f, +as, +d}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{d, e, Con{Cd.Frame{f, v}, on(fs, kf)}}}, v => Cd.Step.next{Cd.State{d, e, Con{Cd.Frame{f, v}, fs}}}, kf, +v => {==})
    case Cd.Code.tup{+q, +a, +b, +d}:
      with2.on(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.next{Cd.State{d, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), on(fs, kf)}}, x => y => Cd.Step.next{Cd.State{d, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}}, kf, +x => +y => {==})
    case Cd.Code.con{+a, +b, +d}:
      with2.on(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.next{Cd.State{d, Cd.Val.snoc(e, Cd.Val.con{x, y}), on(fs, kf)}}, x => y => Cd.Step.next{Cd.State{d, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}}, kf, +x => +y => {==})
    case Cd.Code.clo{+d, +f, +as, +c2}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, v}), on(fs, kf)}}, v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, v}), fs}}, kf, +v => {==})
    case Cd.Code.exp{+f, +as, +c2}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f, v}), on(fs, kf)}}, v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f, v}), fs}}, kf, +v => {==})
    case Cd.Code.pap{+k, +d, +a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, v}), on(fs, kf)}}, v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, v}), fs}}, kf, +v => {==})
    case Cd.Code.open{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.open(v, c2, e, on(fs, kf)), v => Cd.Step.open(v, c2, e, fs), kf, +v => open.on(v, c2, e, fs, kf))
    case Cd.Code.split{+d, +a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.split(d, v, c2, e, on(fs, kf)), v => Cd.Step.split(d, v, c2, e, fs), kf, +v => split.on(v, d, c2, e, fs, kf))
    case Cd.Code.unpair{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.unpair(v, c2, e, on(fs, kf)), v => Cd.Step.unpair(v, c2, e, fs), kf, +v => unpair.on(v, c2, e, fs, kf))
    case Cd.Code.data{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, on(fs, kf)}), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), kf, +v => if.on(Cd.Val.is_data(v), c2, e, fs, kf))
    case Cd.Code.mat{+a, +k, +h, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.mat(v, k, h, m, e, on(fs, kf)), v => Cd.Step.mat(v, k, h, m, e, fs), kf, +v => mat.on(v, k, h, m, e, fs, kf))
    case Cd.Code.case{+a, +k, +n, +h, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.case(v, k, n, h, m, e, on(fs, kf)), v => Cd.Step.case(v, k, n, h, m, e, fs), kf, +v => case.on(v, k, n, h, m, e, fs, kf))
    case Cd.Code.rfl{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.rfl(v, Cd.State{c2, e, on(fs, kf)}), v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), kf, +v => rfl.on(v, c2, e, fs, kf))
    case Cd.Code.min{+a, +b}:
      with2.on(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.min(x, y, on(fs, kf)), x => y => Cd.Step.min(x, y, fs), kf, +x => +y => min.on(x, y, fs, kf))
    case Cd.Code.cut{+as, +c2}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, v, on(fs, kf)}}, v => Cd.Step.next{Cd.State{c2, v, fs}}, kf, +v => {==})
    case Cd.Code.more{+a, +h, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.more(v, h, m, e, on(fs, kf)), v => Cd.Step.more(v, h, m, e, fs), kf, +v => more.on(v, h, m, e, fs, kf))
    case Cd.Code.stuck{}:
      {==}

# Runs
# ----

def is_done(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.done{_}:
      True{}
    case _:
      False{}

def is_next(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

# a step that does not go on is not one that does
def next.no(-X: Type, -s: Cd.Step, -t: Cd.State, hs: {is_next(s) == False{} : Bool}, e: {s == Cd.Step.next{t} : Cd.Step}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, is_next(s), False{}, Equal.sym(Bool, is_next(s), True{}, Equal.cong(Cd.Step, Bool, z => is_next(z), s, Cd.Step.next{t}, e)), hs))

def done.no(-X: Type, -s: Cd.Step, -v: Cd.Val, hs: {is_done(s) == False{} : Bool}, e: {s == Cd.Step.done{v} : Cd.Step}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, is_done(s), False{}, Equal.sym(Bool, is_done(s), True{}, Equal.cong(Cd.Step, Bool, z => is_done(z), s, Cd.Step.done{v}, e)), hs))

# where a run with no frames below it is, the run on kf is too, up to its end
def run.on(n: Nat, s: Cd.Step, +kd: List<&2, Cd.Def>, +x: Cd.State, +kf: List<&2, Cd.Frame>, h: {Cd.State.run(n, kd, s) == Cd.Step.next{x} : Cd.Step}) -> {Cd.State.run(n, kd, Step.on(s, kf)) == Step.on(Cd.Step.next{x}, kf) : Cd.Step}:
  match n s:
    case 0n +s0:
      Equal.cong(Cd.Step, Cd.Step, z => Step.on(z, kf), s0, Cd.Step.next{x}, h)
    case 1n++p Cd.Step.next{Cd.State{+c, +e, +fs}}:
      %Equal.sym(Cd.Step, Cd.State.step(kd, Cd.State{c, e, on(fs, kf)}), Step.on(Cd.State.step(kd, Cd.State{c, e, fs}), kf), step.on(c, kd, e, fs, kf)) : {Cd.State.run(p, kd, _) == Step.on(Cd.Step.next{x}, kf) : Cd.Step}
      run.on(p, Cd.State.step(kd, Cd.State{c, e, fs}), kd, x, kf, h)
    case 1n+_ Cd.Step.done{+v}:
      next.no({Cd.State.run(n, kd, Cd.Step.ret(v, kf)) == Step.on(Cd.Step.next{x}, kf) : Cd.Step}, Cd.Step.done{v}, x, {==}, h)
    case 1n+_ Cd.Step.stuck{}:
      next.no({Cd.Step.stuck{} == Step.on(Cd.Step.next{x}, kf) : Cd.Step}, Cd.Step.stuck{}, x, {==}, h)
    case 1n+_ Cd.Step.wrong{}:
      next.no({Cd.Step.wrong{} == Step.on(Cd.Step.next{x}, kf) : Cd.Step}, Cd.Step.wrong{}, x, {==}, h)

# the last state before the end v
def Last(+kd: List<&2, Cd.Def>, -s: Cd.Step, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.State, t => K.P2({Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step}, {Cd.State.step(kd, t) == Cd.Step.done{v} : Cd.Step})>>

def last.s(+kd: List<&2, Cd.Def>, +t: Cd.State, +u: Cd.State, -v: Cd.Val, e: {Cd.State.step(kd, t) == Cd.Step.next{u} : Cd.Step}, h: Last(kd, Cd.Step.next{u}, v)) -> Last(kd, Cd.Step.next{t}, v):
  (+j, +x, ej, es) = h
  (1n+j, x, (%Equal.sym(Cd.Step, Cd.State.step(kd, t), Cd.Step.next{u}, e) : {Cd.State.run(j, kd, _) == Cd.Step.next{x} : Cd.Step}; ej : {Cd.State.run(1n+j, kd, Cd.Step.next{t}) == Cd.Step.next{x} : Cd.Step}), es)

def last.of(n: Nat, s: Cd.Step, +kd: List<&2, Cd.Def>, +t: Cd.State, +v: Cd.Val, +e: {Cd.State.step(kd, t) == s : Cd.Step}, h: {Cd.State.run(n, kd, s) == Cd.Step.done{v} : Cd.Step}) -> Last(kd, Cd.Step.next{t}, v):
  match n s:
    case 0n +s0:
      (0n, t, {==}, Equal.trans(Cd.Step, Cd.State.step(kd, t), s0, Cd.Step.done{v}, e, h))
    case 1n++p Cd.Step.next{+u}:
      last.s(kd, t, u, v, e, last.of(p, Cd.State.step(kd, u), kd, u, v, {==}, h))
    case 1n+_ Cd.Step.done{+w}:
      (0n, t, {==}, Equal.trans(Cd.Step, Cd.State.step(kd, t), Cd.Step.done{w}, Cd.Step.done{v}, e, h))
    case 1n+_ Cd.Step.stuck{}:
      done.no(Last(kd, Cd.Step.next{t}, v), Cd.Step.stuck{}, v, {==}, h)
    case 1n+_ Cd.Step.wrong{}:
      done.no(Last(kd, Cd.Step.next{t}, v), Cd.Step.wrong{}, v, {==}, h)

def last(n: Nat, +kd: List<&2, Cd.Def>, +t: Cd.State, +v: Cd.Val, h: {Cd.State.run(n, kd, Cd.Step.next{t}) == Cd.Step.done{v} : Cd.Step}) -> Last(kd, Cd.Step.next{t}, v):
  match n:
    case 0n:
      done.no(Last(kd, Cd.Step.next{t}, v), Cd.Step.next{t}, v, {==}, h)
    case 1n+p:
      last.of(p, Cd.State.step(kd, t), kd, t, v, {==}, h)

# Steps that end no run
# ---------------------

# the step s is no end
def Goes(-s: Cd.Step) -> Data:
  {is_done(s) == False{} : Bool}

def goes.with(m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Step, h: @+x: Cd.Val -> Goes(f(x))) -> Goes(Cd.Step.with(m, f)):
  match m:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def goes.with2(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val -> Cd.Step, h: @+x: Cd.Val -> @+y: Cd.Val -> Goes(f(x, y))) -> Goes(Cd.Step.with2(m, n, f)):
  match m n:
    case Some{+x} Some{+y}:
      h(x, y)
    case Some{+x} None{}:
      {==}
    case None{} _:
      {==}

def goes.if(ok: Bool, -t: Cd.State) -> Goes(Cd.Step.if(ok, t)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def goes.tup(dead: Bool, -q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.eval.tup(dead, q, a, b, fs)):
  match dead:
    case True{}:
      {==}
    case False{}:
      {==}

def goes.jump(d: Maybe<&2, Cd.Def>, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.jump(d, fs)):
  match d:
    case Some{Cd.Def.run{_, _}}:
      {==}
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case None{}:
      {==}

def goes.call(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.call(d, vs, fs)):
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
      {==}

def goes.pap(ok: Bool, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, -vs: Cd.Val, -d: Bool, -x: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.app.pap(ok, kd, k, vs, d, x, fs)):
  match ok:
    case True{}:
      goes.call(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs)
    case False{}:
      {==}

def goes.app(+kd: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, -x: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.app(kd, d, f, x, fs)):
  match f:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{d2, g, vs}:
      goes.if(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs})
    case Cd.Val.pap{+k, d2, vs}:
      goes.pap(Cd.Bool.is_eq(d, d2), kd, k, vs, d, x, fs)
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.apply.if(dead: Bool, t: Bool, +kd: List<&2, Cd.Def>, f: Cd.Val, -x: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.apply.if(kd, dead, t, f, x, fs)):
  match dead t:
    case True{} _:
      goes.app(kd, True{}, f, x, fs)
    case False{} False{}:
      goes.app(kd, False{}, f, x, fs)
    case False{} True{}:
      {==}

def goes.apply.arg(+q: List<&2, Word(8n)>, p: Cd.Val, +t: Bool, +kd: List<&2, Cd.Def>, f: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.apply(kd, t, f, Cd.Val.con{Cd.Val.lab{q}, p}, fs)):
  match p:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{x, rest}:
      goes.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, kd, f, x, Cd.Step.apply.rest(t, rest, fs))

def goes.apply(a: Cd.Val, +p: Cd.Val, +t: Bool, +kd: List<&2, Cd.Def>, f: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.apply(kd, t, f, Cd.Val.con{a, p}, fs)):
  match a:
    case Cd.Val.lab{+q}:
      goes.apply.arg(q, p, t, kd, f, fs)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.more(v: Cd.Val, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.more(v, h, m, e, fs)):
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.open(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.open(v, c, e, fs)):
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.split(v: Cd.Val, +d: Bool, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.split(d, v, c, e, fs)):
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{q, a, b}:
      goes.if(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), Cd.State{c, Cd.Val.snoc(Cd.Val.snoc(e, a), b), fs})
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.unpair(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.unpair(v, c, e, fs)):
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.rfl(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.rfl(v, Cd.State{c, e, fs})):
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.pick(hit: Bool, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.pick(hit, h, m, e, fs)):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def goes.mat(v: Cd.Val, +k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.mat(v, k, h, m, e, fs)):
  match v:
    case Cd.Val.lab{j}:
      goes.pick(Sd.Name.is_eq(j, k), h, m, e, fs)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.hit(vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.case.hit(vs, h, e, fs)):
  match vs:
    case Some{_}:
      {==}
    case None{}:
      {==}

def goes.case.if(hit: Bool, vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.case.if(hit, vs, h, m, e, fs)):
  match hit:
    case True{}:
      goes.hit(vs, h, e, fs)
    case False{}:
      {==}

def goes.ctor(q: Bk.Quan, a: Cd.Val, +b: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.case(Cd.Val.tup{q, a, b}, k, n, h, m, e, fs)):
  match q a:
    case Bk.Quan.Q0{} Cd.Val.lab{_}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.con{_, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.lab{j}:
      goes.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, b), h, m, e, fs)
    case Bk.Quan.Q1{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.con{_, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.lab{j}:
      goes.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, b), h, m, e, fs)
    case Bk.Quan.Q2{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.con{_, _}:
      {==}

def goes.case(v: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.case(v, k, n, h, m, e, fs)):
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{q, a, +b}:
      goes.ctor(q, a, b, k, n, h, m, e, fs)
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# The last block
# --------------

def F(fs: List<&2, Cd.Frame>) -> Nat:
  Sp.Frames.words(fs)

def W(v: Cd.Val) -> Nat:
  Sp.Val.words(v, False{})

def dval(s: Cd.Step, d: Cd.Val) -> Cd.Val:
  match s:
    case Cd.Step.done{v}:
      v
    case _:
      d

def done.inj(+v: Cd.Val, +w: Cd.Val, e: {Cd.Step.done{v} == Cd.Step.done{w} : Cd.Step}) -> {v == w : Cd.Val}:
  Equal.cong(Cd.Step, Cd.Val, t => dval(t, v), Cd.Step.done{v}, Cd.Step.done{w}, e)

# a value that a block gives to the frames fs ends the run when there are none
def ret.last(+x: Cd.Val, fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.ret(x, fs) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))):
  match fs:
    case Nil{}:
      %done.inj(x, v, h) : Li.Le(Nat.add(W(_), F(kf)), Nat.add(W(x), F(kf)))
      Sz.le.refl(Nat.add(W(x), F(kf)))
    case Con{Cd.Frame{+f, +vs}, +rest}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(Con{Cd.Frame{f, vs}, rest}, kf)))), Cd.Step.next{Cd.State{f, Cd.Val.snoc(vs, x), rest}}, v, {==}, h)

def M(m: Maybe<&2, Cd.Val>) -> Nat:
  Sp.Maybe.words(m)

def ret.m(m: Maybe<&2, Cd.Val>, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.with(m, x => Cd.Step.ret(x, fs)) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(M(m), F(on(fs, kf)))):
  match m:
    case Some{+x}:
      ret.last(x, fs, v, kf, h)
    case None{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)

def eval.last(x: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.eval(x, fs) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))):
  match x:
    case Cd.Val.lab{+k}:
      ret.last(Cd.Val.lab{k}, fs, v, kf, h)
    case Cd.Val.rfl{}:
      ret.last(Cd.Val.rfl{}, fs, v, kf, h)
    case Cd.Val.opq{}:
      ret.last(Cd.Val.opq{}, fs, v, kf, h)
    case Cd.Val.tup{+q, +a, +b}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(W(Cd.Val.tup{q, a, b}), F(on(fs, kf)))), Cd.Step.eval.tup(Cd.Quan.is_dead(q), q, a, b, fs), v, goes.tup(Cd.Quan.is_dead(q), q, a, b, fs), h)
    case Cd.Val.fun{+d, +f, +us}:
      ret.last(Cd.Val.fun{d, f, us}, fs, v, kf, h)
    case Cd.Val.pap{+k, +d, +us}:
      ret.last(Cd.Val.pap{k, d, us}, fs, v, kf, h)
    case Cd.Val.exp{+f, +us}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(W(Cd.Val.exp{f, us}), F(on(fs, kf)))), Cd.Step.next{Cd.State{f, us, fs}}, v, {==}, h)
    case Cd.Val.nil{}:
      ret.last(Cd.Val.nil{}, fs, v, kf, h)
    case Cd.Val.con{+a, +b}:
      ret.last(Cd.Val.con{a, b}, fs, v, kf, h)

def eval.m(m: Maybe<&2, Cd.Val>, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.with(m, x => Cd.Step.eval(x, fs)) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(M(m), F(on(fs, kf)))):
  match m:
    case Some{+x}:
      eval.last(x, fs, v, kf, h)
    case None{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)

def lit.last(x: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.lit(x, fs) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))):
  match x:
    case Cd.Val.lab{+k}:
      ret.last(Cd.Val.lab{k}, fs, v, kf, h)
    case Cd.Val.rfl{}:
      ret.last(Cd.Val.rfl{}, fs, v, kf, h)
    case Cd.Val.opq{}:
      ret.last(Cd.Val.opq{}, fs, v, kf, h)
    case Cd.Val.tup{+q, +a, +b}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(W(Cd.Val.tup{q, a, b}), F(on(fs, kf)))), Cd.Step.lit(Cd.Val.tup{q, a, b}, fs), v, {==}, h)
    case Cd.Val.fun{+d, +f, +us}:
      ret.last(Cd.Val.fun{d, f, us}, fs, v, kf, h)
    case Cd.Val.pap{+k, +d, +us}:
      ret.last(Cd.Val.pap{k, d, us}, fs, v, kf, h)
    case Cd.Val.exp{+f, +us}:
      ret.last(Cd.Val.exp{f, us}, fs, v, kf, h)
    case Cd.Val.nil{}:
      ret.last(Cd.Val.nil{}, fs, v, kf, h)
    case Cd.Val.con{+a, +b}:
      ret.last(Cd.Val.con{a, b}, fs, v, kf, h)

def apply.last(xs: Cd.Val, +t: Bool, +kd: List<&2, Cd.Def>, +g: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.apply(kd, t, g, xs, fs) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(xs)), F(on(fs, kf)))):
  match xs:
    case Cd.Val.lab{+k}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(Cd.Val.lab{k})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case Cd.Val.rfl{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(Cd.Val.rfl{})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case Cd.Val.opq{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(Cd.Val.opq{})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case Cd.Val.tup{+q, +a, +b}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(Cd.Val.tup{q, a, b})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case Cd.Val.fun{+d, +f, +us}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(Cd.Val.fun{d, f, us})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case Cd.Val.pap{+k, +d, +us}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(Cd.Val.pap{k, d, us})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case Cd.Val.exp{+f, +us}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(Cd.Val.exp{f, us})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case Cd.Val.nil{}:
      %Equal.sym(Nat, Nat.add(W(g), 0n), W(g), K.add_zero(W(g))) : Li.Le(Nat.add(W(v), F(kf)), Nat.add(_, F(on(fs, kf))))
      ret.last(g, fs, v, kf, h)
    case Cd.Val.con{+a, +b}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), W(Cd.Val.con{a, b})), F(on(fs, kf)))), Cd.Step.apply(kd, t, g, Cd.Val.con{a, b}, fs), v, goes.apply(a, b, t, kd, g, fs), h)

def apply.m(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, +t: Bool, +kd: List<&2, Cd.Def>, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.with2(m, n, g => xs => Cd.Step.apply(kd, t, g, xs, fs)) == Cd.Step.done{v} : Cd.Step}) ->
  Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(M(m), M(n)), F(on(fs, kf)))):
  match m n:
    case Some{+g} Some{+xs}:
      apply.last(xs, t, kd, g, fs, v, kf, h)
    case Some{+g} None{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g), 0n), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case None{} +n0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(M(n0), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)

def le.up.s(a: Nat, b: Nat, h: Li.Le(a, b)) -> Li.Le(a, 1n+b):
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ff(Li.Le(1n+p, 1n), h)
    case 1n+p 1n+q:
      le.up.s(p, q, h)

def le.up(+a: Nat, +b: Nat, +c: Nat, h: Li.Le(a, c)) -> Li.Le(a, Nat.add(b, c)):
  match b:
    case 0n:
      h
    case 1n+p:
      le.up.s(a, Nat.add(p, c), le.up(a, p, c, h))

def min.last(m: Maybe<Bk.Term>, +n: Nat, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.min.of(m, fs) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))):
  match m:
    case None{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Var{_}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Ref{_}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Ann{_, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Let{_, _, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Typ{_}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Min{_, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.All{_, _, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Lam{_, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.App{_, _, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Sig{_, _, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Tup{_, _, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Prj{_}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Enu{_}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Lab{+k}}:
      le.up(Nat.add(W(v), F(kf)), n, F(on(fs, kf)), ret.last(Cd.Val.lab{k}, fs, v, kf, h))
    case Some{Bk.Term.Mat{_, _, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Efq{}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Eql{_, _, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Rfl{}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Some{Bk.Term.Rwt{_, _, _}}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)

def min.vals(x: Cd.Val, y: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.min(x, y, fs) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y)), F(on(fs, kf)))):
  match x y:
    case Cd.Val.lab{+i} Cd.Val.lab{+j}:
      min.last(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), 0n, fs, v, kf, h)
    case Cd.Val.lab{_} Cd.Val.rfl{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(Cd.Val.rfl{})), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.opq{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(Cd.Val.opq{})), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.tup{+q, +a, +b}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(Cd.Val.tup{q, a, b})), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.fun{+d, +f, +us}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(Cd.Val.fun{d, f, us})), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.pap{+k, +d, +us}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(Cd.Val.pap{k, d, us})), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.exp{+f, +us}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(Cd.Val.exp{f, us})), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.nil{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(Cd.Val.nil{})), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.con{+a, +b}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(Cd.Val.con{a, b})), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.rfl{} +y0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(Cd.Val.rfl{}), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.opq{} +y0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(Cd.Val.opq{}), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.tup{+q, +a, +b} +y0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(Cd.Val.tup{q, a, b}), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.fun{+d, +f, +us} +y0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(Cd.Val.fun{d, f, us}), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.pap{+k, +d, +us} +y0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(Cd.Val.pap{k, d, us}), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.exp{+f, +us} +y0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(Cd.Val.exp{f, us}), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.nil{} +y0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(Cd.Val.nil{}), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.con{+a, +b} +y0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(Cd.Val.con{a, b}), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)

def min.m(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.with2(m, n, x => y => Cd.Step.min(x, y, fs)) == Cd.Step.done{v} : Cd.Step}) -> Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(M(m), M(n)), F(on(fs, kf)))):
  match m n:
    case Some{+x} Some{+y}:
      min.vals(x, y, fs, v, kf, h)
    case Some{+x} None{}:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), 0n), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)
    case None{} +n0:
      done.no(Li.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, M(n0)), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h)

# K ends a block with the value v and the frames kf, when it holds w words
def Holds(-w: Maybe<&2, Nat>, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, u => K.P2({w == Some{u} : Maybe<&2, Nat>}, Li.Le(Nat.add(W(v), F(kf)), u))>

def holds.no(+c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, g: Goes(Cd.State.step(kd, Cd.State{c, e, fs})), h: {Cd.State.step(kd, Cd.State{c, e, fs}) == Cd.Step.done{v} : Cd.Step}) -> Holds(Sp.State.words(kd, Cd.State{c, e, on(fs, kf)}), v, kf):
  done.no(Holds(Sp.State.words(kd, Cd.State{c, e, on(fs, kf)}), v, kf), Cd.State.step(kd, Cd.State{c, e, fs}), v, g, h)

# the state whose step ends the run with v, on the frames kf
def holds(c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.State.step(kd, Cd.State{c, e, fs}) == Cd.Step.done{v} : Cd.Step}) -> Holds(Sp.State.words(kd, Cd.State{c, e, on(fs, kf)}), v, kf):
  match c:
    case Cd.Code.ret{+a}:
      (Nat.add(M(Cd.Atom.val(kd, e, a)), F(on(fs, kf))), {==}, ret.m(Cd.Atom.val(kd, e, a), fs, v, kf, h))
    case Cd.Code.lit{+x}:
      (Nat.add(W(x), F(on(fs, kf))), {==}, lit.last(x, fs, v, kf, h))
    case Cd.Code.eval{+a}:
      (Nat.add(M(Cd.Atom.val(kd, e, a)), F(on(fs, kf))), {==}, eval.m(Cd.Atom.val(kd, e, a), fs, v, kf, h))
    case Cd.Code.apply{+t, +f, +p}:
      (Nat.add(Nat.add(M(Cd.Atom.val(kd, e, f)), M(Cd.Atom.val(kd, e, p))), F(on(fs, kf))), {==}, apply.m(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, p), t, kd, fs, v, kf, h))
    case Cd.Code.min{+a, +b}:
      (Nat.add(Nat.add(M(Cd.Atom.val(kd, e, a)), M(Cd.Atom.val(kd, e, b))), F(on(fs, kf))), {==}, min.m(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), fs, v, kf, h))
    case Cd.Code.app{+d, +f, +x0}:
      holds.no(Cd.Code.app{d, f, x0}, kd, e, fs, v, kf, goes.with2(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, x0), g => y => Cd.Step.app(kd, d, g, y, fs), +g => +y => goes.app(kd, d, g, y, fs)), h)
    case Cd.Code.call{+k, +as}:
      holds.no(Cd.Code.call{k, as}, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.call(Cd.Def.find(kd, k), v, fs), +v => goes.call(Cd.Def.find(kd, k), v, fs)), h)
    case Cd.Code.jump{+k}:
      holds.no(Cd.Code.jump{k}, kd, e, fs, v, kf, goes.jump(Cd.Def.find(kd, k), fs), h)
    case Cd.Code.push{+f, +as, +d}:
      holds.no(Cd.Code.push{f, as, d}, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{d, e, Con{Cd.Frame{f, v}, fs}}}, +v => {==}), h)
    case Cd.Code.tup{+q, +a, +b, +d}:
      holds.no(Cd.Code.tup{q, a, b, d}, kd, e, fs, v, kf, goes.with2(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.next{Cd.State{d, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}}, +x => +y => {==}), h)
    case Cd.Code.con{+a, +b, +d}:
      holds.no(Cd.Code.con{a, b, d}, kd, e, fs, v, kf, goes.with2(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.next{Cd.State{d, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}}, +x => +y => {==}), h)
    case Cd.Code.clo{+d, +f, +as, +c2}:
      holds.no(Cd.Code.clo{d, f, as, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, v}), fs}}, +v => {==}), h)
    case Cd.Code.exp{+f, +as, +c2}:
      holds.no(Cd.Code.exp{f, as, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f, v}), fs}}, +v => {==}), h)
    case Cd.Code.pap{+k, +d, +a, +c2}:
      holds.no(Cd.Code.pap{k, d, a, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, v}), fs}}, +v => {==}), h)
    case Cd.Code.open{+a, +c2}:
      holds.no(Cd.Code.open{a, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.open(v, c2, e, fs), +v => goes.open(v, c2, e, fs)), h)
    case Cd.Code.split{+d, +a, +c2}:
      holds.no(Cd.Code.split{d, a, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.split(d, v, c2, e, fs), +v => goes.split(v, d, c2, e, fs)), h)
    case Cd.Code.unpair{+a, +c2}:
      holds.no(Cd.Code.unpair{a, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.unpair(v, c2, e, fs), +v => goes.unpair(v, c2, e, fs)), h)
    case Cd.Code.data{+a, +c2}:
      holds.no(Cd.Code.data{a, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), +v => goes.if(Cd.Val.is_data(v), Cd.State{c2, e, fs})), h)
    case Cd.Code.mat{+a, +k, +m1, +m2}:
      holds.no(Cd.Code.mat{a, k, m1, m2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.mat(v, k, m1, m2, e, fs), +v => goes.mat(v, k, m1, m2, e, fs)), h)
    case Cd.Code.case{+a, +k, +n, +m1, +m2}:
      holds.no(Cd.Code.case{a, k, n, m1, m2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.case(v, k, n, m1, m2, e, fs), +v => goes.case(v, k, n, m1, m2, e, fs)), h)
    case Cd.Code.rfl{+a, +c2}:
      holds.no(Cd.Code.rfl{a, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), +v => goes.rfl(v, c2, e, fs)), h)
    case Cd.Code.cut{+as, +c2}:
      holds.no(Cd.Code.cut{as, c2}, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, v, fs}}, +v => {==}), h)
    case Cd.Code.more{+a, +m1, +m2}:
      holds.no(Cd.Code.more{a, m1, m2}, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.more(v, m1, m2, e, fs), +v => goes.more(v, m1, m2, e, fs)), h)
    case Cd.Code.stuck{}:
      holds.no(Cd.Code.stuck{}, kd, e, fs, v, kf, {==}, h)

# from the step s, K gets to the value v for the frames kf in a step or more, and the
# last block on the way ends with v: at its end, K holds v and kf
def Gets(+kd: List<&2, Cd.Def>, -s: Cd.Step, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.State, t => K.P2({Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step},
    K.P2({Cd.State.step(kd, t) == Cd.Step.ret(v, kf) : Cd.Step}, Holds(Sp.State.words(kd, t), v, kf)))>>

def gets.of(+kd: List<&2, Cd.Def>, +s: Cd.Step, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +m: Nat, t: Cd.State, +e: {Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step}, +g: {Cd.State.step(kd, t) == Cd.Step.done{v} : Cd.Step}) -> Gets(kd, Step.on(s, kf), v, kf):
  match t:
    case Cd.State{+c, +x, +fs}:
      (m, Cd.State{c, x, on(fs, kf)}, run.on(m, s, kd, Cd.State{c, x, fs}, kf, e),
        Equal.trans(Cd.Step, Cd.State.step(kd, Cd.State{c, x, on(fs, kf)}), Step.on(Cd.State.step(kd, Cd.State{c, x, fs}), kf), Cd.Step.ret(v, kf), step.on(c, kd, x, fs, kf), Equal.cong(Cd.Step, Cd.Step, z => Step.on(z, kf), Cd.State.step(kd, Cd.State{c, x, fs}), Cd.Step.done{v}, g)),
        holds(c, kd, x, fs, v, kf, g))

def gets.last(+kd: List<&2, Cd.Def>, +t: Cd.State, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: Last(kd, Cd.Step.next{t}, v)) -> Gets(kd, Step.on(Cd.Step.next{t}, kf), v, kf):
  (+m, +x, +e, +g) = h
  gets.of(kd, Cd.Step.next{t}, v, kf, m, x, e, g)

# a run with no frames below it that ends with v gives v to any frames kf
def gets.on(+n: Nat, +kd: List<&2, Cd.Def>, +t: Cd.State, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.State.run(n, kd, Cd.Step.next{t}) == Cd.Step.done{v} : Cd.Step}) -> Gets(kd, Step.on(Cd.Step.next{t}, kf), v, kf):
  gets.last(kd, t, v, kf, last(n, kd, t, v, h))
