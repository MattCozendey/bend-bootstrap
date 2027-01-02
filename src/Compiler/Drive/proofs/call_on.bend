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
import ../../../Shared/proofs/lin.bend as L
import ../../Naive/proofs/size.bend as Sz
import ../../../Shared/proofs/split.bend as By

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
      s
    case Cd.Step.wrong{}:
      s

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
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def if.on(ok: Bool, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.if(ok, Cd.State{c, e, on(fs, kf)}) == Step.on(Cd.Step.if(ok, Cd.State{c, e, fs}), kf) : Cd.Step}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def call.on(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.call(d, vs, on(fs, kf)) == Step.on(Cd.Step.call(d, vs, fs), kf) : Cd.Step}:
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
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
    case Cd.Val.fun{d2, g, +vs}:
      if.on(Cd.Bool.is_eq(d, d2), g, Cd.Val.snoc(vs, x), fs, kf)
    case Cd.Val.pap{+k, d2, +vs}:
      By.bool(Cd.Bool.is_eq(d, d2), ok => {Cd.Step.app.pap(ok, kd, k, vs, d, x, on(fs, kf)) == Step.on(Cd.Step.app.pap(ok, kd, k, vs, d, x, fs), kf) : Cd.Step}, call.on(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs, kf), {==})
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
      match a:
        case Cd.Val.lab{+q}:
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
              %{\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @xs2: Cd.Val -> {on(Cd.Step.apply.rest(t, xs2, fs), kf) == Cd.Step.apply.rest(t, xs2, on(fs, kf)) : List<&2, Cd.Frame>}}(rest) : {Cd.Step.apply.if(kd, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, _) == Step.on(Cd.Step.apply(kd, t, f, Cd.Val.con{Cd.Val.lab{q}, p}, fs), kf) : Cd.Step}
              {\{True: _ => app.on(kd, True{}, f, x, Cd.Step.apply.rest(t, rest, fs), kf); \{False: \{False: app.on(kd, False{}, f, x, Cd.Step.apply.rest(t, rest, fs), kf); \{True: {==}; \{}}}; \{}}} : @dead2: Bool -> @t2: Bool -> {Cd.Step.apply.if(kd, dead2, t2, f, x, on(Cd.Step.apply.rest(t, rest, fs), kf)) == Step.on(Cd.Step.apply.if(kd, dead2, t2, f, x, Cd.Step.apply.rest(t, rest, fs)), kf) : Cd.Step}}(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t)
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

def case.if.on(hit: Bool, vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.case.if(hit, vs, h, m, e, on(fs, kf)) == Step.on(Cd.Step.case.if(hit, vs, h, m, e, fs), kf) : Cd.Step}:
  match hit:
    case True{}:
      By.maybe(Cd.Val, vs, vs2 => {Cd.Step.case.hit(vs2, h, e, on(fs, kf)) == Step.on(Cd.Step.case.hit(vs2, h, e, fs), kf) : Cd.Step}, {==}, _ => {==})
    case False{}:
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

def min.on(a: Cd.Val, b: Cd.Val, +fs: List<&2, Cd.Frame>, +kf: List<&2, Cd.Frame>) -> {Cd.Step.min(a, b, on(fs, kf)) == Step.on(Cd.Step.min(a, b, fs), kf) : Cd.Step}:
  match a b:
    case Cd.Val.lab{i} Cd.Val.lab{j}:
      {\{None: {==}; \{Some: \{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: +k => ret.on(Cd.Val.lab{k}, fs, kf); \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rfl: {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}; \{}}} : @m2: Maybe<Bk.Term> -> {Cd.Step.min.of(m2, on(fs, kf)) == Step.on(Cd.Step.min.of(m2, fs), kf) : Cd.Step}}(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}))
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
      match v:
        case Cd.Val.lab{+k2}:
          ret.on(v, fs, kf)
        case Cd.Val.rfl{}:
          ret.on(v, fs, kf)
        case Cd.Val.opq{}:
          ret.on(v, fs, kf)
        case Cd.Val.tup{_, _, _}:
          {==}
        case Cd.Val.fun{+d2, +f2, +vs}:
          ret.on(v, fs, kf)
        case Cd.Val.pap{+k2, +d2, +vs}:
          ret.on(v, fs, kf)
        case Cd.Val.exp{+f2, +vs}:
          ret.on(v, fs, kf)
        case Cd.Val.nil{}:
          ret.on(v, fs, kf)
        case Cd.Val.con{+a2, +b2}:
          ret.on(v, fs, kf)
    case Cd.Code.eval{+a}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.eval(v, on(fs, kf)), v => Cd.Step.eval(v, fs), kf, +v => {\{Cd.Val.lab: +k3 => ret.on(Cd.Val.lab{k3}, fs, kf); \{Cd.Val.rfl: ret.on(Cd.Val.rfl{}, fs, kf); \{Cd.Val.opq: ret.on(Cd.Val.opq{}, fs, kf); \{Cd.Val.tup: +q2 => +a3 => +b3 => By.bool(Cd.Quan.is_dead(q2), dead => {Cd.Step.eval.tup(dead, q2, a3, b3, on(fs, kf)) == Step.on(Cd.Step.eval.tup(dead, q2, a3, b3, fs), kf) : Cd.Step}, {==}, {==}); \{Cd.Val.fun: +d3 => +f3 => +vs2 => ret.on(Cd.Val.fun{d3, f3, vs2}, fs, kf); \{Cd.Val.pap: +k3 => +d3 => +vs2 => ret.on(Cd.Val.pap{k3, d3, vs2}, fs, kf); \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: ret.on(Cd.Val.nil{}, fs, kf); \{Cd.Val.con: +a3 => +b3 => ret.on(Cd.Val.con{a3, b3}, fs, kf); \{}}}}}}}}}} : @v2: Cd.Val -> {Cd.Step.eval(v2, on(fs, kf)) == Step.on(Cd.Step.eval(v2, fs), kf) : Cd.Step}}(v))
    case Cd.Code.app{+d, +f, +x}:
      with2.on(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, x), g => y => Cd.Step.app(kd, d, g, y, on(fs, kf)), g => y => Cd.Step.app(kd, d, g, y, fs), kf, +g => +y => app.on(kd, d, g, y, fs, kf))
    case Cd.Code.apply{+t, +f, +p}:
      with2.on(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, p), g => xs => Cd.Step.apply(kd, t, g, xs, on(fs, kf)), g => xs => Cd.Step.apply(kd, t, g, xs, fs), kf, +g => +xs => apply.on(xs, t, kd, g, fs, kf))
    case Cd.Code.call{+k, +as}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.call(Cd.Def.find(kd, k), v, on(fs, kf)), v => Cd.Step.call(Cd.Def.find(kd, k), v, fs), kf, +v => call.on(Cd.Def.find(kd, k), v, fs, kf))
    case Cd.Code.jump{+k}:
      {\{Some: \{Cd.Def.run: _ => _ => {==}; \{Cd.Def.fun: _ => _ => _ => {==}; \{}}}; \{None: {==}; \{}}} : @d4: Maybe<&2, Cd.Def> -> {Cd.Step.jump(d4, on(fs, kf)) == Step.on(Cd.Step.jump(d4, fs), kf) : Cd.Step}}(Cd.Def.find(kd, k))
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
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.open(v, c2, e, on(fs, kf)), v => Cd.Step.open(v, c2, e, fs), kf, +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v4: Cd.Val -> {Cd.Step.open(v4, c2, e, on(fs, kf)) == Step.on(Cd.Step.open(v4, c2, e, fs), kf) : Cd.Step}}(v))
    case Cd.Code.split{+d, +a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.split(d, v, c2, e, on(fs, kf)), v => Cd.Step.split(d, v, c2, e, fs), kf, +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: q3 => a4 => b4 => if.on(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q3)), c2, Cd.Val.snoc(Cd.Val.snoc(e, a4), b4), fs, kf); \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v5: Cd.Val -> {Cd.Step.split(d, v5, c2, e, on(fs, kf)) == Step.on(Cd.Step.split(d, v5, c2, e, fs), kf) : Cd.Step}}(v))
    case Cd.Code.unpair{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.unpair(v, c2, e, on(fs, kf)), v => Cd.Step.unpair(v, c2, e, fs), kf, +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v6: Cd.Val -> {Cd.Step.unpair(v6, c2, e, on(fs, kf)) == Step.on(Cd.Step.unpair(v6, c2, e, fs), kf) : Cd.Step}}(v))
    case Cd.Code.data{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, on(fs, kf)}), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), kf, +v => if.on(Cd.Val.is_data(v), c2, e, fs, kf))
    case Cd.Code.mat{+a, +k, +h, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.mat(v, k, h, m, e, on(fs, kf)), v => Cd.Step.mat(v, k, h, m, e, fs), kf, +v => {\{Cd.Val.lab: j => By.bool(Sd.Name.is_eq(j, k), hit => {Cd.Step.pick(hit, h, m, e, on(fs, kf)) == Step.on(Cd.Step.pick(hit, h, m, e, fs), kf) : Cd.Step}, {==}, {==}); \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v7: Cd.Val -> {Cd.Step.mat(v7, k, h, m, e, on(fs, kf)) == Step.on(Cd.Step.mat(v7, k, h, m, e, fs), kf) : Cd.Step}}(v))
    case Cd.Code.case{+a, +k, +n, +h, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.case(v, k, n, h, m, e, on(fs, kf)), v => Cd.Step.case(v, k, n, h, m, e, fs), kf, +v => case.on(v, k, n, h, m, e, fs, kf))
    case Cd.Code.rfl{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.rfl(v, Cd.State{c2, e, on(fs, kf)}), v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), kf, +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v8: Cd.Val -> {Cd.Step.rfl(v8, Cd.State{c2, e, on(fs, kf)}) == Step.on(Cd.Step.rfl(v8, Cd.State{c2, e, fs}), kf) : Cd.Step}}(v))
    case Cd.Code.min{+a, +b}:
      with2.on(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.min(x, y, on(fs, kf)), x => y => Cd.Step.min(x, y, fs), kf, +x => +y => min.on(x, y, fs, kf))
    case Cd.Code.cut{+as, +c2}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, v, on(fs, kf)}}, v => Cd.Step.next{Cd.State{c2, v, fs}}, kf, +v => {==})
    case Cd.Code.more{+a, +h, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.more(v, h, m, e, on(fs, kf)), v => Cd.Step.more(v, h, m, e, fs), kf, +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v3: Cd.Val -> {Cd.Step.more(v3, h, m, e, on(fs, kf)) == Step.on(Cd.Step.more(v3, h, m, e, fs), kf) : Cd.Step}}(v))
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
      next.no({Cd.State.run(n, kd, Cd.Step.ret(v, kf)) == Step.on(Cd.Step.next{x}, kf) : Cd.Step}, s, x, {==}, h)
    case 1n+_ Cd.Step.stuck{}:
      next.no({s == Step.on(Cd.Step.next{x}, kf) : Cd.Step}, s, x, {==}, h)
    case 1n+_ Cd.Step.wrong{}:
      next.no({s == Step.on(Cd.Step.next{x}, kf) : Cd.Step}, s, x, {==}, h)

# the last state before the end v
def Last(+kd: List<&2, Cd.Def>, -s: Cd.Step, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.State, t => K.P2({Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step}, {Cd.State.step(kd, t) == Cd.Step.done{v} : Cd.Step})>>

def last.of(n: Nat, s: Cd.Step, +kd: List<&2, Cd.Def>, +t: Cd.State, +v: Cd.Val, +e: {Cd.State.step(kd, t) == s : Cd.Step}, h: {Cd.State.run(n, kd, s) == Cd.Step.done{v} : Cd.Step}) -> Last(kd, Cd.Step.next{t}, v):
  match n s:
    case 0n +s0:
      (0n, t, {==}, Equal.trans(Cd.Step, Cd.State.step(kd, t), s0, Cd.Step.done{v}, e, h))
    case 1n++p Cd.Step.next{+u}:
      {\{Tuple: +j => \{Tuple: +x => \{Tuple: ej => es => (1n+j, x, (%Equal.sym(Cd.Step, Cd.State.step(kd, t), Cd.Step.next{u}, e) : {Cd.State.run(j, kd, _) == Cd.Step.next{x} : Cd.Step}; ej : {Cd.State.run(1n+j, kd, Cd.Step.next{t}) == Cd.Step.next{x} : Cd.Step}), es); \{}}; \{}}; \{}} : @h2: Last(kd, Cd.Step.next{u}, v) -> Last(kd, Cd.Step.next{t}, v)}(last.of(p, Cd.State.step(kd, u), kd, u, v, {==}, h))
    case 1n+_ Cd.Step.done{+w}:
      (0n, t, {==}, Equal.trans(Cd.Step, Cd.State.step(kd, t), s, Cd.Step.done{v}, e, h))
    case 1n+_ Cd.Step.stuck{}:
      done.no(Last(kd, Cd.Step.next{t}, v), s, v, {==}, h)
    case 1n+_ Cd.Step.wrong{}:
      done.no(Last(kd, Cd.Step.next{t}, v), s, v, {==}, h)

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
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def goes.if(ok: Bool, -t: Cd.State) -> Goes(Cd.Step.if(ok, t)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def goes.call(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.call(d, vs, fs)):
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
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
    case Cd.Val.fun{d2, g, +vs}:
      goes.if(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs})
    case Cd.Val.pap{+k, d2, +vs}:
      By.bool(Cd.Bool.is_eq(d, d2), ok => Goes(Cd.Step.app.pap(ok, kd, k, vs, d, x, fs)), goes.call(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs), {==})
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def goes.case.if(hit: Bool, vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) -> Goes(Cd.Step.case.if(hit, vs, h, m, e, fs)):
  match hit:
    case True{}:
      By.maybe(Cd.Val, vs, vs2 => Goes(Cd.Step.case.hit(vs2, h, e, fs)), {==}, _ => {==})
    case False{}:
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

# a value that a block gives to the frames fs ends the run when there are none
def ret.last(+x: Cd.Val, fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.ret(x, fs) == Cd.Step.done{v} : Cd.Step}) -> L.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))):
  match fs:
    case Nil{}:
      %Equal.cong(Cd.Step, Cd.Val, t => dval(t, x), Cd.Step.done{x}, Cd.Step.done{v}, h) : L.Le(Nat.add(W(_), F(kf)), Nat.add(W(x), F(kf)))
      Sz.le.refl(Nat.add(W(x), F(kf)))
    case Con{Cd.Frame{+f, +vs}, +rest}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))), Cd.Step.next{Cd.State{f, Cd.Val.snoc(vs, x), rest}}, v, {==}, h)

def M(m: Maybe<&2, Cd.Val>) -> Nat:
  Sp.Maybe.words(m)

def eval.last(x: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.eval(x, fs) == Cd.Step.done{v} : Cd.Step}) -> L.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))):
  match x:
    case Cd.Val.lab{+k}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.rfl{}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.opq{}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.tup{+q, +a, +b}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))), Cd.Step.eval.tup(Cd.Quan.is_dead(q), q, a, b, fs), v, By.bool(Cd.Quan.is_dead(q), dead => Goes(Cd.Step.eval.tup(dead, q, a, b, fs)), {==}, {==}), h)
    case Cd.Val.fun{+d, +f, +us}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.pap{+k, +d, +us}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.exp{+f, +us}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))), Cd.Step.next{Cd.State{f, us, fs}}, v, {==}, h)
    case Cd.Val.nil{}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.con{+a, +b}:
      ret.last(x, fs, v, kf, h)

def lit.last(x: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.lit(x, fs) == Cd.Step.done{v} : Cd.Step}) -> L.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))):
  match x:
    case Cd.Val.lab{+k}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.rfl{}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.opq{}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.tup{+q, +a, +b}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(W(x), F(on(fs, kf)))), Cd.Step.lit(x, fs), v, {==}, h)
    case Cd.Val.fun{+d, +f, +us}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.pap{+k, +d, +us}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.exp{+f, +us}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.nil{}:
      ret.last(x, fs, v, kf, h)
    case Cd.Val.con{+a, +b}:
      ret.last(x, fs, v, kf, h)

def le.up.s(a: Nat, b: Nat, h: L.Le(a, b)) -> L.Le(a, 1n+b):
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ff(L.Le(1n+p, 1n), h)
    case 1n+p 1n+q:
      le.up.s(p, q, h)

def le.up(+a: Nat, +b: Nat, +c: Nat, h: L.Le(a, c)) -> L.Le(a, Nat.add(b, c)):
  match b:
    case 0n:
      h
    case 1n+p:
      le.up.s(a, Nat.add(p, c), le.up(a, p, c, h))

def min.vals(x: Cd.Val, y: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.Step.min(x, y, fs) == Cd.Step.done{v} : Cd.Step}) -> L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y)), F(on(fs, kf)))):
  match x y:
    case Cd.Val.lab{+i} Cd.Val.lab{+j}:
      {\{None: h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Some: \{Bk.Term.Var: _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Ref: _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Ann: _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Let: _ => _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Typ: _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Min: _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.All: _ => _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Lam: _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.App: _ => _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Sig: _ => _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Tup: _ => _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Prj: _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Enu: _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Lab: +k2 => h2 => le.up(Nat.add(W(v), F(kf)), 0n, F(on(fs, kf)), ret.last(Cd.Val.lab{k2}, fs, v, kf, h2)); \{Bk.Term.Mat: _ => _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Efq: h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Eql: _ => _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Rfl: h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{Bk.Term.Rwt: _ => _ => _ => h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h2); \{}}}}}}}}}}}}}}}}}}}}; \{}}} : @m2: Maybe<Bk.Term> -> @h2: {Cd.Step.min.of(m2, fs) == Cd.Step.done{v} : Cd.Step} -> L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf))))}(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), h)
    case Cd.Val.lab{_} Cd.Val.rfl{}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(y)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.opq{}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(y)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.tup{+q, +a, +b}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(y)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.fun{+d, +f, +us}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(y)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.pap{+k, +d, +us}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(y)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.exp{+f, +us}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(y)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.nil{}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(y)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.lab{_} Cd.Val.con{+a, +b}:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, W(y)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.rfl{} +y0:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.opq{} +y0:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.tup{+q, +a, +b} +y0:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.fun{+d, +f, +us} +y0:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.pap{+k, +d, +us} +y0:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.exp{+f, +us} +y0:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.nil{} +y0:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)
    case Cd.Val.con{+a, +b} +y0:
      done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x), W(y0)), F(on(fs, kf)))), Cd.Step.stuck{}, v, {==}, h)

# K ends a block with the value v and the frames kf, when it holds w words
def Holds(-w: Maybe<&2, Nat>, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, u => K.P2({w == Some{u} : Maybe<&2, Nat>}, L.Le(Nat.add(W(v), F(kf)), u))>

def holds.no(+c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, g: Goes(Cd.State.step(kd, Cd.State{c, e, fs})), h: {Cd.State.step(kd, Cd.State{c, e, fs}) == Cd.Step.done{v} : Cd.Step}) -> Holds(Sp.State.words(kd, Cd.State{c, e, on(fs, kf)}), v, kf):
  done.no(Holds(Sp.State.words(kd, Cd.State{c, e, on(fs, kf)}), v, kf), Cd.State.step(kd, Cd.State{c, e, fs}), v, g, h)

# the state whose step ends the run with v, on the frames kf
def holds(c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.State.step(kd, Cd.State{c, e, fs}) == Cd.Step.done{v} : Cd.Step}) -> Holds(Sp.State.words(kd, Cd.State{c, e, on(fs, kf)}), v, kf):
  match c:
    case Cd.Code.ret{+a}:
      (Nat.add(M(Cd.Atom.val(kd, e, a)), F(on(fs, kf))), {==}, By.maybe(Cd.Val, Cd.Atom.val(kd, e, a), m => @h2: {Cd.Step.with(m, x2 => Cd.Step.ret(x2, fs)) == Cd.Step.done{v} : Cd.Step} -> L.Le(Nat.add(W(v), F(kf)), Nat.add(M(m), F(on(fs, kf)))), h2 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h2), +x2 => h2 => ret.last(x2, fs, v, kf, h2))(h))
    case Cd.Code.lit{+x}:
      (Nat.add(W(x), F(on(fs, kf))), {==}, lit.last(x, fs, v, kf, h))
    case Cd.Code.eval{+a}:
      (Nat.add(M(Cd.Atom.val(kd, e, a)), F(on(fs, kf))), {==}, By.maybe(Cd.Val, Cd.Atom.val(kd, e, a), m3 => @h3: {Cd.Step.with(m3, x3 => Cd.Step.eval(x3, fs)) == Cd.Step.done{v} : Cd.Step} -> L.Le(Nat.add(W(v), F(kf)), Nat.add(M(m3), F(on(fs, kf)))), h3 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(0n, F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h3), +x3 => h3 => eval.last(x3, fs, v, kf, h3))(h))
    case Cd.Code.apply{+t, +f, +p}:
      (Nat.add(Nat.add(M(Cd.Atom.val(kd, e, f)), M(Cd.Atom.val(kd, e, p))), F(on(fs, kf))), {==}, {\{Some: +g2 => \{Some: \{Cd.Val.lab: +k2 => h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), W(Cd.Val.lab{k2})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{Cd.Val.rfl: h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), W(Cd.Val.rfl{})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{Cd.Val.opq: h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), W(Cd.Val.opq{})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{Cd.Val.tup: +q3 => +a3 => +b3 => h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), W(Cd.Val.tup{q3, a3, b3})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{Cd.Val.fun: +d3 => +f2 => +us => h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), W(Cd.Val.fun{d3, f2, us})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{Cd.Val.pap: +k2 => +d3 => +us => h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), W(Cd.Val.pap{k2, d3, us})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{Cd.Val.exp: +f2 => +us => h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), W(Cd.Val.exp{f2, us})), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{Cd.Val.nil: h4 => (%Equal.sym(Nat, Nat.add(W(g2), 0n), W(g2), K.add_zero(W(g2))) : L.Le(Nat.add(W(v), F(kf)), Nat.add(_, F(on(fs, kf)))); ret.last(g2, fs, v, kf, h4)); \{Cd.Val.con: +a3 => +b3 => h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), W(Cd.Val.con{a3, b3})), F(on(fs, kf)))), Cd.Step.apply(kd, t, g2, Cd.Val.con{a3, b3}, fs), v, {\{Cd.Val.lab: +q22 => \{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: x4 => rest => {\{True: _ => goes.app(kd, True{}, g2, x4, Cd.Step.apply.rest(t, rest, fs)); \{False: \{False: goes.app(kd, False{}, g2, x4, Cd.Step.apply.rest(t, rest, fs)); \{True: {==}; \{}}}; \{}}} : @dead2: Bool -> @t2: Bool -> Goes(Cd.Step.apply.if(kd, dead2, t2, g2, x4, Cd.Step.apply.rest(t, rest, fs)))}(Sd.Name.is_eq(q22, Cd.Name.quan(True{})), t); \{}}}}}}}}}}; \{Cd.Val.rfl: +p2 => {==}; \{Cd.Val.opq: +p2 => {==}; \{Cd.Val.tup: _ => _ => _ => +p2 => {==}; \{Cd.Val.fun: _ => _ => _ => +p2 => {==}; \{Cd.Val.pap: _ => _ => _ => +p2 => {==}; \{Cd.Val.exp: _ => _ => +p2 => {==}; \{Cd.Val.nil: +p2 => {==}; \{Cd.Val.con: _ => _ => +p2 => {==}; \{}}}}}}}}}} : @a22: Cd.Val -> @+p2: Cd.Val -> Goes(Cd.Step.apply(kd, t, g2, Cd.Val.con{a22, p2}, fs))}(a3, b3), h4); \{}}}}}}}}}}; \{None: h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(g2), 0n), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{}}}; \{None: +n0 => h4 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(M(n0), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h4); \{}}} : @m4: Maybe<&2, Cd.Val> -> @n2: Maybe<&2, Cd.Val> -> @h4: {Cd.Step.with2(m4, n2, g3 => xs2 => Cd.Step.apply(kd, t, g3, xs2, fs)) == Cd.Step.done{v} : Cd.Step} -> L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(M(m4), M(n2)), F(on(fs, kf))))}(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, p), h))
    case Cd.Code.min{+a, +b}:
      (Nat.add(Nat.add(M(Cd.Atom.val(kd, e, a)), M(Cd.Atom.val(kd, e, b))), F(on(fs, kf))), {==}, {\{Some: +x5 => \{Some: +y2 => h5 => min.vals(x5, y2, fs, v, kf, h5); \{None: h5 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(W(x5), 0n), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h5); \{}}}; \{None: +n02 => h5 => done.no(L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(0n, M(n02)), F(on(fs, kf)))), Cd.Step.wrong{}, v, {==}, h5); \{}}} : @m5: Maybe<&2, Cd.Val> -> @n3: Maybe<&2, Cd.Val> -> @h5: {Cd.Step.with2(m5, n3, x6 => y3 => Cd.Step.min(x6, y3, fs)) == Cd.Step.done{v} : Cd.Step} -> L.Le(Nat.add(W(v), F(kf)), Nat.add(Nat.add(M(m5), M(n3)), F(on(fs, kf))))}(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), h))
    case Cd.Code.app{+d, +f, +x0}:
      holds.no(c, kd, e, fs, v, kf, goes.with2(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, x0), g => y => Cd.Step.app(kd, d, g, y, fs), +g => +y => goes.app(kd, d, g, y, fs)), h)
    case Cd.Code.call{+k, +as}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.call(Cd.Def.find(kd, k), v, fs), +v => goes.call(Cd.Def.find(kd, k), v, fs)), h)
    case Cd.Code.jump{+k}:
      holds.no(c, kd, e, fs, v, kf, {\{Some: \{Cd.Def.run: _ => _ => {==}; \{Cd.Def.fun: _ => _ => _ => {==}; \{}}}; \{None: {==}; \{}}} : @d2: Maybe<&2, Cd.Def> -> Goes(Cd.Step.jump(d2, fs))}(Cd.Def.find(kd, k)), h)
    case Cd.Code.push{+f, +as, +d}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{d, e, Con{Cd.Frame{f, v}, fs}}}, +v => {==}), h)
    case Cd.Code.tup{+q, +a, +b, +d}:
      holds.no(c, kd, e, fs, v, kf, goes.with2(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.next{Cd.State{d, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}}, +x => +y => {==}), h)
    case Cd.Code.con{+a, +b, +d}:
      holds.no(c, kd, e, fs, v, kf, goes.with2(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.next{Cd.State{d, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}}, +x => +y => {==}), h)
    case Cd.Code.clo{+d, +f, +as, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, v}), fs}}, +v => {==}), h)
    case Cd.Code.exp{+f, +as, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f, v}), fs}}, +v => {==}), h)
    case Cd.Code.pap{+k, +d, +a, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, v}), fs}}, +v => {==}), h)
    case Cd.Code.open{+a, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.open(v, c2, e, fs), +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v3: Cd.Val -> Goes(Cd.Step.open(v3, c2, e, fs))}(v)), h)
    case Cd.Code.split{+d, +a, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.split(d, v, c2, e, fs), +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: q2 => a2 => b2 => goes.if(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q2)), Cd.State{c2, Cd.Val.snoc(Cd.Val.snoc(e, a2), b2), fs}); \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v4: Cd.Val -> Goes(Cd.Step.split(d, v4, c2, e, fs))}(v)), h)
    case Cd.Code.unpair{+a, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.unpair(v, c2, e, fs), +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v5: Cd.Val -> Goes(Cd.Step.unpair(v5, c2, e, fs))}(v)), h)
    case Cd.Code.data{+a, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), +v => goes.if(Cd.Val.is_data(v), Cd.State{c2, e, fs})), h)
    case Cd.Code.mat{+a, +k, +m1, +m2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.mat(v, k, m1, m2, e, fs), +v => {\{Cd.Val.lab: j => By.bool(Sd.Name.is_eq(j, k), hit => Goes(Cd.Step.pick(hit, m1, m2, e, fs)), {==}, {==}); \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v7: Cd.Val -> Goes(Cd.Step.mat(v7, k, m1, m2, e, fs))}(v)), h)
    case Cd.Code.case{+a, +k, +n, +m1, +m2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.case(v, k, n, m1, m2, e, fs), +v => goes.case(v, k, n, m1, m2, e, fs)), h)
    case Cd.Code.rfl{+a, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v6: Cd.Val -> Goes(Cd.Step.rfl(v6, Cd.State{c2, e, fs}))}(v)), h)
    case Cd.Code.cut{+as, +c2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, v, fs}}, +v => {==}), h)
    case Cd.Code.more{+a, +m1, +m2}:
      holds.no(c, kd, e, fs, v, kf, goes.with(Cd.Atom.val(kd, e, a), v => Cd.Step.more(v, m1, m2, e, fs), +v => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v2: Cd.Val -> Goes(Cd.Step.more(v2, m1, m2, e, fs))}(v)), h)
    case Cd.Code.stuck{}:
      holds.no(c, kd, e, fs, v, kf, {==}, h)

# from the step s, K gets to the value v for the frames kf in a step or more, and the
# last block on the way ends with v: at its end, K holds v and kf
def Gets(+kd: List<&2, Cd.Def>, -s: Cd.Step, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.State, t => K.P2({Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step},
    K.P2({Cd.State.step(kd, t) == Cd.Step.ret(v, kf) : Cd.Step}, Holds(Sp.State.words(kd, t), v, kf)))>>

# a run with no frames below it that ends with v gives v to any frames kf
def gets.on(+n: Nat, +kd: List<&2, Cd.Def>, +t: Cd.State, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: {Cd.State.run(n, kd, Cd.Step.next{t}) == Cd.Step.done{v} : Cd.Step}) -> Gets(kd, Step.on(Cd.Step.next{t}, kf), v, kf):
  {\{Tuple: +m => \{Tuple: +x => \{Tuple: +e => +g => {\{Cd.State: +c => +x2 => +fs => +e2 => +g2 => (m, Cd.State{c, x2, on(fs, kf)}, run.on(m, Cd.Step.next{t}, kd, Cd.State{c, x2, fs}, kf, e2), Equal.trans(Cd.Step, Cd.State.step(kd, Cd.State{c, x2, on(fs, kf)}), Step.on(Cd.State.step(kd, Cd.State{c, x2, fs}), kf), Cd.Step.ret(v, kf), step.on(c, kd, x2, fs, kf), Equal.cong(Cd.Step, Cd.Step, z => Step.on(z, kf), Cd.State.step(kd, Cd.State{c, x2, fs}), Cd.Step.done{v}, g2)), holds(c, kd, x2, fs, v, kf, g2)); \{}} : @t2: Cd.State -> @+e2: {Cd.State.run(m, kd, Cd.Step.next{t}) == Cd.Step.next{t2} : Cd.Step} -> @+g2: {Cd.State.step(kd, t2) == Cd.Step.done{v} : Cd.Step} -> Gets(kd, Step.on(Cd.Step.next{t}, kf), v, kf)}(x, e, g); \{}}; \{}}; \{}} : @h3: Last(kd, Cd.Step.next{t}, v) -> Gets(kd, Step.on(Cd.Step.next{t}, kf), v, kf)}(By.nat(n, n2 => @h2: {Cd.State.run(n2, kd, Cd.Step.next{t}) == Cd.Step.done{v} : Cd.Step} -> Last(kd, Cd.Step.next{t}, v), h2 => done.no(Last(kd, Cd.Step.next{t}, v), Cd.Step.next{t}, v, {==}, h2), p => h2 => last.of(p, Cd.State.step(kd, t), kd, t, v, {==}, h2))(h))
