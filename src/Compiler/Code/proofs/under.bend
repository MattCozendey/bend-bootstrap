# Kinds: a run on frames that nothing is known of
# ===============================================
#
# A run on some frames does what it does with none, until it gives them a value.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../impl.bend as Cd
import ../spec.bend as Ks
import ./kinds.bend as K
import ./run.bend as R
import ./fine.bend as F

# Places on frames
# ----------------

# the frames fs, then the frames bs
def Up(fs: List<&2, Cd.Frame>, bs: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  List.append(&2, Cd.Frame, fs, bs)

# the place s, on the frames bs
def on(s: Cd.Step, bs: List<&2, Cd.Frame>) -> Cd.Step:
  match s:
    case Cd.Step.next{Cd.State{c, e, fs}}:
      Cd.Step.next{Cd.State{c, e, Up(fs, bs)}}
    case Cd.Step.done{v}:
      Cd.Step.ret(v, bs)
    case Cd.Step.stuck{}:
      Cd.Step.stuck{}
    case Cd.Step.wrong{}:
      Cd.Step.wrong{}

# Steps
# -----
#
# What a step does on the frames fs, it does on more frames below.

def ret.on(-v: Cd.Val, fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.ret(v, Up(fs, bs)) == on(Cd.Step.ret(v, fs), bs) : Cd.Step}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{_, _}, _}:
      {==}

def lit.on(v: Cd.Val, fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.lit(v, Up(fs, bs)) == on(Cd.Step.lit(v, fs), bs) : Cd.Step}:
  match v:
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{+k}:
      ret.on(Cd.Val.lab{k}, fs, bs)
    case Cd.Val.rfl{}:
      ret.on(Cd.Val.rfl{}, fs, bs)
    case Cd.Val.opq{}:
      ret.on(Cd.Val.opq{}, fs, bs)
    case Cd.Val.fun{+d, +g, +vs}:
      ret.on(Cd.Val.fun{d, g, vs}, fs, bs)
    case Cd.Val.exp{+g, +vs}:
      ret.on(Cd.Val.exp{g, vs}, fs, bs)
    case Cd.Val.pap{+k, +d, +vs}:
      ret.on(Cd.Val.pap{k, d, vs}, fs, bs)
    case Cd.Val.nil{}:
      ret.on(Cd.Val.nil{}, fs, bs)
    case Cd.Val.con{+a, +b}:
      ret.on(Cd.Val.con{a, b}, fs, bs)

def tup.on(dead: Bool, -q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.eval.tup(dead, q, a, b, Up(fs, bs)) == on(Cd.Step.eval.tup(dead, q, a, b, fs), bs) : Cd.Step}:
  match dead:
    case True{}:
      {==}
    case False{}:
      {==}

def eval.on(v: Cd.Val, fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.eval(v, Up(fs, bs)) == on(Cd.Step.eval(v, fs), bs) : Cd.Step}:
  match v:
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.tup{+q, a, b}:
      tup.on(Cd.Quan.is_dead(q), q, a, b, fs, bs)
    case Cd.Val.lab{+k}:
      ret.on(Cd.Val.lab{k}, fs, bs)
    case Cd.Val.rfl{}:
      ret.on(Cd.Val.rfl{}, fs, bs)
    case Cd.Val.opq{}:
      ret.on(Cd.Val.opq{}, fs, bs)
    case Cd.Val.fun{+d, +g, +vs}:
      ret.on(Cd.Val.fun{d, g, vs}, fs, bs)
    case Cd.Val.pap{+k, +d, +vs}:
      ret.on(Cd.Val.pap{k, d, vs}, fs, bs)
    case Cd.Val.nil{}:
      ret.on(Cd.Val.nil{}, fs, bs)
    case Cd.Val.con{+a, +b}:
      ret.on(Cd.Val.con{a, b}, fs, bs)

def if.on(ok: Bool, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.if(ok, Cd.State{c, e, Up(fs, bs)}) == on(Cd.Step.if(ok, Cd.State{c, e, fs}), bs) : Cd.Step}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def jump.on(d: Maybe<&2, Cd.Def>, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.jump(d, Up(fs, bs)) == on(Cd.Step.jump(d, fs), bs) : Cd.Step}:
  match d:
    case Some{Cd.Def.run{_, _}}:
      {==}
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case None{}:
      {==}

def call.on(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.call(d, vs, Up(fs, bs)) == on(Cd.Step.call(d, vs, fs), bs) : Cd.Step}:
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
      {==}

def pap.on(ok: Bool, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, -vs: Cd.Val, -d: Bool, -x: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) ->
  {Cd.Step.app.pap(ok, kd, k, vs, d, x, Up(fs, bs)) == on(Cd.Step.app.pap(ok, kd, k, vs, d, x, fs), bs) : Cd.Step}:
  match ok:
    case True{}:
      call.on(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), fs, bs)
    case False{}:
      {==}

def app.on(+kd: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, -x: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.app(kd, d, f, x, Up(fs, bs)) == on(Cd.Step.app(kd, d, f, x, fs), bs) : Cd.Step}:
  match f:
    case Cd.Val.fun{d2, g, vs}:
      if.on(Cd.Bool.is_eq(d, d2), g, Cd.Val.snoc(vs, x), fs, bs)
    case Cd.Val.pap{k, d2, vs}:
      pap.on(Cd.Bool.is_eq(d, d2), kd, k, vs, d, x, fs, bs)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def rest.on(-t: Bool, xs: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.apply.rest(t, xs, Up(fs, bs)) == Up(Cd.Step.apply.rest(t, xs, fs), bs) : List<&2, Cd.Frame>}:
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
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def apply.if(+kd: List<&2, Cd.Def>, dead: Bool, t: Bool, f: Cd.Val, -x: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) ->
  {Cd.Step.apply.if(kd, dead, t, f, x, Up(fs, bs)) == on(Cd.Step.apply.if(kd, dead, t, f, x, fs), bs) : Cd.Step}:
  match dead t:
    case True{} _:
      app.on(kd, True{}, f, x, fs, bs)
    case False{} False{}:
      app.on(kd, False{}, f, x, fs, bs)
    case False{} True{}:
      {==}

def apply.arg(+kd: List<&2, Cd.Def>, +t: Bool, +f: Cd.Val, +q: List<&2, Word(8n)>, +x: Cd.Val, +more: Cd.Val, +fs: List<&2, Cd.Frame>, +bs: List<&2, Cd.Frame>) ->
  {Cd.Step.apply(kd, t, f, Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{x, more}}, Up(fs, bs)) == on(Cd.Step.apply(kd, t, f, Cd.Val.con{Cd.Val.lab{q}, Cd.Val.con{x, more}}, fs), bs) : Cd.Step}:
  +dead = Sd.Name.is_eq(q, Cd.Name.quan(True{}))
  %Equal.sym(List<&2, Cd.Frame>, Cd.Step.apply.rest(t, more, Up(fs, bs)), Up(Cd.Step.apply.rest(t, more, fs), bs), rest.on(t, more, fs, bs)) :
    {Cd.Step.apply.if(kd, dead, t, f, x, _) == on(Cd.Step.apply.if(kd, dead, t, f, x, Cd.Step.apply.rest(t, more, fs)), bs) : Cd.Step}
  apply.if(kd, dead, t, f, x, Cd.Step.apply.rest(t, more, fs), bs)

def apply.on(+kd: List<&2, Cd.Def>, +t: Bool, +f: Cd.Val, xs: Cd.Val, +fs: List<&2, Cd.Frame>, +bs: List<&2, Cd.Frame>) -> {Cd.Step.apply(kd, t, f, xs, Up(fs, bs)) == on(Cd.Step.apply(kd, t, f, xs, fs), bs) : Cd.Step}:
  match xs:
    case Cd.Val.nil{}:
      ret.on(f, fs, bs)
    case Cd.Val.con{a, b}:
      match a:
        case Cd.Val.lab{+q}:
          match b:
            case Cd.Val.con{+x, +more}:
              apply.arg(kd, t, f, q, x, more, fs, bs)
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
            case Cd.Val.exp{_, _}:
              {==}
            case Cd.Val.pap{_, _, _}:
              {==}
            case Cd.Val.nil{}:
              {==}
        case Cd.Val.rfl{}:
          {==}
        case Cd.Val.opq{}:
          {==}
        case Cd.Val.tup{_, _, _}:
          {==}
        case Cd.Val.fun{_, _, _}:
          {==}
        case Cd.Val.exp{_, _}:
          {==}
        case Cd.Val.pap{_, _, _}:
          {==}
        case Cd.Val.nil{}:
          {==}
        case Cd.Val.con{_, _}:
          {==}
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
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def more.on(v: Cd.Val, -a: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.more(v, a, m, e, Up(fs, bs)) == on(Cd.Step.more(v, a, m, e, fs), bs) : Cd.Step}:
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
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def open.on(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.open(v, c, e, Up(fs, bs)) == on(Cd.Step.open(v, c, e, fs), bs) : Cd.Step}:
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
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def split.on(+d: Bool, v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.split(d, v, c, e, Up(fs, bs)) == on(Cd.Step.split(d, v, c, e, fs), bs) : Cd.Step}:
  match v:
    case Cd.Val.tup{q, a, b}:
      if.on(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), c, Cd.Val.snoc(Cd.Val.snoc(e, a), b), fs, bs)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def unpair.on(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.unpair(v, c, e, Up(fs, bs)) == on(Cd.Step.unpair(v, c, e, fs), bs) : Cd.Step}:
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
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def pick.on(hit: Bool, -a: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.pick(hit, a, m, e, Up(fs, bs)) == on(Cd.Step.pick(hit, a, m, e, fs), bs) : Cd.Step}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def mat.on(v: Cd.Val, +k: List<&2, Word(8n)>, -a: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.mat(v, k, a, m, e, Up(fs, bs)) == on(Cd.Step.mat(v, k, a, m, e, fs), bs) : Cd.Step}:
  match v:
    case Cd.Val.lab{j}:
      pick.on(Sd.Name.is_eq(j, k), a, m, e, fs, bs)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def case.if(hit: Bool, vs: Maybe<&2, Cd.Val>, -a: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) ->
  {Cd.Step.case.if(hit, vs, a, m, e, Up(fs, bs)) == on(Cd.Step.case.if(hit, vs, a, m, e, fs), bs) : Cd.Step}:
  match hit vs:
    case True{} Some{_}:
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def case.pair(q: Bk.Quan, x: Cd.Val, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -a: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) ->
  {Cd.Step.case(Cd.Val.tup{q, x, t}, k, n, a, m, e, Up(fs, bs)) == on(Cd.Step.case(Cd.Val.tup{q, x, t}, k, n, a, m, e, fs), bs) : Cd.Step}:
  match q:
    case Bk.Quan.Q0{}:
      match x:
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
        case Cd.Val.exp{_, _}:
          {==}
        case Cd.Val.pap{_, _, _}:
          {==}
        case Cd.Val.nil{}:
          {==}
        case Cd.Val.con{_, _}:
          {==}
    case Bk.Quan.Q1{}:
      match x:
        case Cd.Val.lab{j}:
          case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), a, m, e, fs, bs)
        case Cd.Val.rfl{}:
          {==}
        case Cd.Val.opq{}:
          {==}
        case Cd.Val.tup{_, _, _}:
          {==}
        case Cd.Val.fun{_, _, _}:
          {==}
        case Cd.Val.exp{_, _}:
          {==}
        case Cd.Val.pap{_, _, _}:
          {==}
        case Cd.Val.nil{}:
          {==}
        case Cd.Val.con{_, _}:
          {==}
    case Bk.Quan.Q2{}:
      match x:
        case Cd.Val.lab{j}:
          case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), a, m, e, fs, bs)
        case Cd.Val.rfl{}:
          {==}
        case Cd.Val.opq{}:
          {==}
        case Cd.Val.tup{_, _, _}:
          {==}
        case Cd.Val.fun{_, _, _}:
          {==}
        case Cd.Val.exp{_, _}:
          {==}
        case Cd.Val.pap{_, _, _}:
          {==}
        case Cd.Val.nil{}:
          {==}
        case Cd.Val.con{_, _}:
          {==}

def case.on(v: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -a: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) ->
  {Cd.Step.case(v, k, n, a, m, e, Up(fs, bs)) == on(Cd.Step.case(v, k, n, a, m, e, fs), bs) : Cd.Step}:
  match v:
    case Cd.Val.tup{q, x, +t}:
      case.pair(q, x, t, k, n, a, m, e, fs, bs)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def rfl.on(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.rfl(v, Cd.State{c, e, Up(fs, bs)}) == on(Cd.Step.rfl(v, Cd.State{c, e, fs}), bs) : Cd.Step}:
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
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def min.of(m: Maybe<Bk.Term>, fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.min.of(m, Up(fs, bs)) == on(Cd.Step.min.of(m, fs), bs) : Cd.Step}:
  match m:
    case Some{Bk.Term.Lab{k}}:
      ret.on(Cd.Val.lab{k}, fs, bs)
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
    case None{}:
      {==}

def min.on(a: Cd.Val, b: Cd.Val, fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>) -> {Cd.Step.min(a, b, Up(fs, bs)) == on(Cd.Step.min(a, b, fs), bs) : Cd.Step}:
  match a:
    case Cd.Val.lab{i}:
      match b:
        case Cd.Val.lab{j}:
          min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), fs, bs)
        case Cd.Val.rfl{}:
          {==}
        case Cd.Val.opq{}:
          {==}
        case Cd.Val.tup{_, _, _}:
          {==}
        case Cd.Val.fun{_, _, _}:
          {==}
        case Cd.Val.exp{_, _}:
          {==}
        case Cd.Val.pap{_, _, _}:
          {==}
        case Cd.Val.nil{}:
          {==}
        case Cd.Val.con{_, _}:
          {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def with.on(v: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Step, -g: Cd.Val -> Cd.Step, -bs: List<&2, Cd.Frame>, h: @+x: Cd.Val -> {f(x) == on(g(x), bs) : Cd.Step}) ->
  {Cd.Step.with(v, f) == on(Cd.Step.with(v, g), bs) : Cd.Step}:
  match v:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def with2.on(v: Maybe<&2, Cd.Val>, u: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val -> Cd.Step, -g: Cd.Val -> Cd.Val -> Cd.Step, -bs: List<&2, Cd.Frame>,
  h: @+x: Cd.Val -> @+y: Cd.Val -> {f(x, y) == on(g(x, y), bs) : Cd.Step}) -> {Cd.Step.with2(v, u, f) == on(Cd.Step.with2(v, u, g), bs) : Cd.Step}:
  match v u:
    case Some{+x} Some{+y}:
      h(x, y)
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

# one step on more frames
def step.on(+kd: List<&2, Cd.Def>, c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +bs: List<&2, Cd.Frame>) -> {Cd.State.step(kd, Cd.State{c, e, Up(fs, bs)}) == on(Cd.State.step(kd, Cd.State{c, e, fs}), bs) : Cd.Step}:
  match c:
    case Cd.Code.ret{+a}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.ret(v, Up(fs, bs)), v => Cd.Step.ret(v, fs), bs, +v => ret.on(v, fs, bs))
    case Cd.Code.lit{+v}:
      lit.on(v, fs, bs)
    case Cd.Code.eval{+a}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.eval(v, Up(fs, bs)), v => Cd.Step.eval(v, fs), bs, +v => eval.on(v, fs, bs))
    case Cd.Code.app{+d, +f, +x0}:
      with2.on(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, x0), x => y => Cd.Step.app(kd, d, x, y, Up(fs, bs)), x => y => Cd.Step.app(kd, d, x, y, fs), bs, +x => +y => app.on(kd, d, x, y, fs, bs))
    case Cd.Code.apply{+t, +f, +p}:
      with2.on(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, p), x => y => Cd.Step.apply(kd, t, x, y, Up(fs, bs)), x => y => Cd.Step.apply(kd, t, x, y, fs), bs, +x => +y => apply.on(kd, t, x, y, fs, bs))
    case Cd.Code.call{+k, +as}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.call(Cd.Def.find(kd, k), v, Up(fs, bs)), v => Cd.Step.call(Cd.Def.find(kd, k), v, fs), bs, +v => call.on(Cd.Def.find(kd, k), v, fs, bs))
    case Cd.Code.jump{+k}:
      jump.on(Cd.Def.find(kd, k), fs, bs)
    case Cd.Code.push{+f, +as, +c2}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, e, Con{Cd.Frame{f, v}, Up(fs, bs)}}}, v => Cd.Step.next{Cd.State{c2, e, Con{Cd.Frame{f, v}, fs}}}, bs, +v => {==})
    case Cd.Code.tup{+q, +a, +b, +c2}:
      with2.on(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), Up(fs, bs)}}, x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}}, bs, +x => +y => {==})
    case Cd.Code.con{+a, +b, +c2}:
      with2.on(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.con{x, y}), Up(fs, bs)}}, x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}}, bs, +x => +y => {==})
    case Cd.Code.clo{+d, +f, +as, +c2}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, v}), Up(fs, bs)}}, v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, v}), fs}}, bs, +v => {==})
    case Cd.Code.exp{+f, +as, +c2}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f, v}), Up(fs, bs)}}, v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f, v}), fs}}, bs, +v => {==})
    case Cd.Code.pap{+k, +d, +a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, v}), Up(fs, bs)}}, v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, v}), fs}}, bs, +v => {==})
    case Cd.Code.open{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.open(v, c2, e, Up(fs, bs)), v => Cd.Step.open(v, c2, e, fs), bs, +v => open.on(v, c2, e, fs, bs))
    case Cd.Code.split{+d, +a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.split(d, v, c2, e, Up(fs, bs)), v => Cd.Step.split(d, v, c2, e, fs), bs, +v => split.on(d, v, c2, e, fs, bs))
    case Cd.Code.unpair{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.unpair(v, c2, e, Up(fs, bs)), v => Cd.Step.unpair(v, c2, e, fs), bs, +v => unpair.on(v, c2, e, fs, bs))
    case Cd.Code.data{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, Up(fs, bs)}), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), bs, +v => if.on(Cd.Val.is_data(v), c2, e, fs, bs))
    case Cd.Code.mat{+a, +k, +c2, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.mat(v, k, c2, m, e, Up(fs, bs)), v => Cd.Step.mat(v, k, c2, m, e, fs), bs, +v => mat.on(v, k, c2, m, e, fs, bs))
    case Cd.Code.case{+a, +k, +n, +c2, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.case(v, k, n, c2, m, e, Up(fs, bs)), v => Cd.Step.case(v, k, n, c2, m, e, fs), bs, +v => case.on(v, k, n, c2, m, e, fs, bs))
    case Cd.Code.rfl{+a, +c2}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.rfl(v, Cd.State{c2, e, Up(fs, bs)}), v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), bs, +v => rfl.on(v, c2, e, fs, bs))
    case Cd.Code.min{+a, +b}:
      with2.on(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), x => y => Cd.Step.min(x, y, Up(fs, bs)), x => y => Cd.Step.min(x, y, fs), bs, +x => +y => min.on(x, y, fs, bs))
    case Cd.Code.cut{+as, +c2}:
      with.on(Cd.Atom.vals(kd, e, as), v => Cd.Step.next{Cd.State{c2, v, Up(fs, bs)}}, v => Cd.Step.next{Cd.State{c2, v, fs}}, bs, +v => {==})
    case Cd.Code.more{+a, +c2, +m}:
      with.on(Cd.Atom.val(kd, e, a), v => Cd.Step.more(v, c2, m, e, Up(fs, bs)), v => Cd.Step.more(v, c2, m, e, fs), bs, +v => more.on(v, c2, m, e, fs, bs))
    case Cd.Code.stuck{}:
      {==}

# Runs
# ----

def Data.if(b: Bool, A: Data, B: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      B

def Alt(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, Bool, b => Data.if(b, A, B)>

# after m steps, at most n, the run from s ends with a value v; on the frames bs, it
# gives them v there
def Gives(-n: Nat, -kd: List<&2, Cd.Def>, -s: Cd.Step, -bs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.Val, v =>
    K.P3(K.True(Nat.is_le(m, n)), {Cd.State.run(m, kd, on(s, bs)) == Cd.Step.ret(v, bs) : Cd.Step}, {Cd.State.run(m, kd, s) == Cd.Step.done{v} : Cd.Step})>>

def Same(-n: Nat, -kd: List<&2, Cd.Def>, -s: Cd.Step, -bs: List<&2, Cd.Frame>) -> Data:
  Alt(Gives(n, kd, s, bs), {Cd.State.run(n, kd, on(s, bs)) == on(Cd.State.run(n, kd, s), bs) : Cd.Step})

def gives.next(-n: Nat, +kd: List<&2, Cd.Def>, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +bs: List<&2, Cd.Frame>, h: Gives(n, kd, Cd.State.step(kd, Cd.State{c, e, fs}), bs)) ->
  Gives(1n+n, kd, Cd.Step.next{Cd.State{c, e, fs}}, bs):
  (+m, +v, l, r, d) = h
  (1n+m, v, l, (%Equal.sym(Cd.Step, Cd.State.step(kd, Cd.State{c, e, Up(fs, bs)}), on(Cd.State.step(kd, Cd.State{c, e, fs}), bs), step.on(kd, c, e, fs, bs)) :
    {Cd.State.run(m, kd, _) == Cd.Step.ret(v, bs) : Cd.Step}; r : {Cd.State.run(1n+m, kd, on(Cd.Step.next{Cd.State{c, e, fs}}, bs)) == Cd.Step.ret(v, bs) : Cd.Step}), d)

def same.of(b: Bool, +n: Nat, +kd: List<&2, Cd.Def>, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +bs: List<&2, Cd.Frame>,
  h: Data.if(b, Gives(n, kd, Cd.State.step(kd, Cd.State{c, e, fs}), bs),
    {Cd.State.run(n, kd, on(Cd.State.step(kd, Cd.State{c, e, fs}), bs)) == on(Cd.State.run(n, kd, Cd.State.step(kd, Cd.State{c, e, fs})), bs) : Cd.Step})) ->
  Same(1n+n, kd, Cd.Step.next{Cd.State{c, e, fs}}, bs):
  match b:
    case True{}:
      (True{}, gives.next(n, kd, c, e, fs, bs, h))
    case False{}:
      (False{}, (%Equal.sym(Cd.Step, Cd.State.step(kd, Cd.State{c, e, Up(fs, bs)}), on(Cd.State.step(kd, Cd.State{c, e, fs}), bs), step.on(kd, c, e, fs, bs)) :
        {Cd.State.run(n, kd, _) == on(Cd.State.run(n, kd, Cd.State.step(kd, Cd.State{c, e, fs})), bs) : Cd.Step}; h
        : {Cd.State.run(1n+n, kd, on(Cd.Step.next{Cd.State{c, e, fs}}, bs)) == on(Cd.State.run(1n+n, kd, Cd.Step.next{Cd.State{c, e, fs}}), bs) : Cd.Step}))

def same.next(+n: Nat, +kd: List<&2, Cd.Def>, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +bs: List<&2, Cd.Frame>, h: Same(n, kd, Cd.State.step(kd, Cd.State{c, e, fs}), bs)) ->
  Same(1n+n, kd, Cd.Step.next{Cd.State{c, e, fs}}, bs):
  (b, g) = h
  same.of(b, n, kd, c, e, fs, bs, g)

# n steps on the frames bs, of any program kd
def same(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +bs: List<&2, Cd.Frame>) -> Same(n, kd, s, bs):
  match n s:
    case 0n _:
      (False{}, {==})
    case 1n++m Cd.Step.next{Cd.State{+c, +e, +fs}}:
      same.next(m, kd, c, e, fs, bs, same(m, kd, Cd.State.step(kd, Cd.State{c, e, fs}), bs))
    case 1n+_ Cd.Step.done{+v}:
      (True{}, (0n, v, {==}, {==}, {==}))
    case 1n+_ Cd.Step.stuck{}:
      (False{}, {==})
    case 1n+_ Cd.Step.wrong{}:
      (False{}, {==})

# The states of a run on frames
# -----------------------------

def bool.no(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def wait.up(fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>, h: K.True(Ks.Frames.wait(fs))) -> K.True(Ks.Frames.wait(Up(fs, bs))):
  match fs:
    case Nil{}:
      Empty.absurd(K.True(Ks.Frames.wait(bs)), (%h : bool.no(_); Unit{} : Empty))
    case Con{_, _}:
      {==}

def ret.up(a: Bool, b: Bool, c: Bool, fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>, e: {Ks.Frames.wait(fs) == b : Bool}, h: K.True(Bool.or(a, Bool.and(b, c)))) -> K.True(Bool.or(a, Bool.and(Ks.Frames.wait(Up(fs, bs)), c))):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      %Equal.sym(Bool, Ks.Frames.wait(Up(fs, bs)), True{}, wait.up(fs, bs, e)) : K.True(Bool.and(_, c))
      h
    case False{} False{}:
      Empty.absurd(K.True(Bool.and(Ks.Frames.wait(Up(fs, bs)), c)), (%h : bool.no(_); Unit{} : Empty))

# a state that is fine is so on more frames
def fine.up(+kd: List<&2, Cd.Def>, c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, -bs: List<&2, Cd.Frame>, h: K.True(Ks.State.is_fine(kd, Cd.State{c, e, fs}))) -> K.True(Ks.State.is_fine(kd, Cd.State{c, e, Up(fs, bs)})):
  match c:
    case Cd.Code.ret{+a}:
      ret.up(Ks.Atom.is_term(kd, e, a), Ks.Frames.wait(fs), Ks.Atom.are_terms(kd, e, a), fs, bs, {==}, h)
    case Cd.Code.lit{_}:
      h
    case Cd.Code.eval{_}:
      h
    case Cd.Code.app{_, _, _}:
      h
    case Cd.Code.apply{_, _, _}:
      h
    case Cd.Code.call{_, _}:
      h
    case Cd.Code.jump{_}:
      h
    case Cd.Code.push{_, _, _}:
      h
    case Cd.Code.tup{_, _, _, _}:
      h
    case Cd.Code.con{_, _, _}:
      h
    case Cd.Code.clo{_, _, _, _}:
      h
    case Cd.Code.exp{_, _, _}:
      h
    case Cd.Code.pap{_, _, _, _}:
      h
    case Cd.Code.open{_, _}:
      h
    case Cd.Code.split{_, _, _}:
      h
    case Cd.Code.unpair{_, _}:
      h
    case Cd.Code.data{_, _}:
      h
    case Cd.Code.mat{_, _, _, _}:
      h
    case Cd.Code.case{_, _, _, _, _}:
      h
    case Cd.Code.rfl{_, _}:
      h
    case Cd.Code.min{_, _}:
      h
    case Cd.Code.cut{_, _}:
      h
    case Cd.Code.more{_, _, _}:
      h
    case Cd.Code.stuck{}:
      h

def state.of(s: Cd.Step, d: Cd.State) -> Cd.State:
  match s:
    case Cd.Step.next{t}:
      t
    case _:
      d

def step.eq(+s: Cd.State, +t: Cd.State, e: {Cd.Step.next{s} == Cd.Step.next{t} : Cd.Step}) -> {s == t : Cd.State}:
  Equal.cong(Cd.Step, Cd.State, x => state.of(x, s), Cd.Step.next{s}, Cd.Step.next{t}, e)

def ends(s: Cd.Step) -> Type:
  match s:
    case Cd.Step.next{_}:
      Empty
    case _:
      Unit

def le.refl(n: Nat) -> K.True(Nat.is_le(n, n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      le.refl(p)

# after at most n steps from s on, the frames bs get a value: the well formed value of a
# term
def Gave(-n: Nat, -kd: List<&2, Cd.Def>, -s: Cd.Step, -bs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.Val, v =>
    K.P3(K.True(Nat.is_le(m, n)), {Cd.State.run(m, kd, s) == Cd.Step.ret(v, bs) : Cd.Step}, K.Wf(v, kd, K.Shape.one{K.Sort.term{}}))>>

# the state t, after n steps, is fine; or the frames bs got a value before
def Und(-n: Nat, -kd: List<&2, Cd.Def>, -s: Cd.Step, -bs: List<&2, Cd.Frame>, -t: Cd.State) -> Data:
  Alt(Gave(n, kd, s, bs), K.True(Ks.State.is_fine(kd, t)))

def und.gave(-n: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, -bs: List<&2, Cd.Frame>, -t: Cd.State, p: K.Dfs(kd, kd), w: K.Wp(s, kd), h: Gives(n, kd, s, bs)) -> Und(n, kd, on(s, bs), bs, t):
  (+m, +v, l, r, d) = h
  (True{}, (m, v, l, r, (%d : K.Wp(_, kd); R.run.wp(m, kd, s, p, w) : K.Wp(Cd.Step.done{v}, kd))))

# r: where the run is with no frames
def und.at(r: Cd.Step, +n: Nat, +kd: List<&2, Cd.Def>, -s: Cd.Step, +bs: List<&2, Cd.Frame>, +t: Cd.State, w: K.Wp(r, kd), e: {Cd.State.run(n, kd, on(s, bs)) == on(r, bs) : Cd.Step}, h: {on(r, bs) == Cd.Step.next{t} : Cd.Step}) ->
  Und(n, kd, on(s, bs), bs, t):
  match r:
    case Cd.Step.next{Cd.State{+c, +x, +fs}}:
      (False{}, (%step.eq(Cd.State{c, x, Up(fs, bs)}, t, h) : K.True(Ks.State.is_fine(kd, _)); fine.up(kd, c, x, fs, bs, F.ws.fine(kd, Cd.State{c, x, fs}, w)) : K.True(Ks.State.is_fine(kd, t))))
    case Cd.Step.done{+v}:
      (True{}, (n, v, le.refl(n), e, w))
    case Cd.Step.stuck{}:
      Empty.absurd(Und(n, kd, on(s, bs), bs, t), (%h : ends(_); Unit{} : Empty))
    case Cd.Step.wrong{}:
      Empty.absurd(Und(n, kd, on(s, bs), bs, t), (%h : ends(_); Unit{} : Empty))

def under.of(b: Bool, +n: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, +bs: List<&2, Cd.Frame>, +t: Cd.State, +p: K.Dfs(kd, kd), w: K.Wp(s, kd), h: {Cd.State.run(n, kd, on(s, bs)) == Cd.Step.next{t} : Cd.Step},
  g: Data.if(b, Gives(n, kd, s, bs), {Cd.State.run(n, kd, on(s, bs)) == on(Cd.State.run(n, kd, s), bs) : Cd.Step})) -> Und(n, kd, on(s, bs), bs, t):
  match b:
    case True{}:
      und.gave(n, kd, s, bs, t, p, w, g)
    case False{}:
      +e = g
      und.at(Cd.State.run(n, kd, s), n, kd, s, bs, t, R.run.wp(n, kd, s, p, w), e, (%e : {_ == Cd.Step.next{t} : Cd.Step}; h : {on(Cd.State.run(n, kd, s), bs) == Cd.Step.next{t} : Cd.Step}))

def under.alt(+n: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, +bs: List<&2, Cd.Frame>, +t: Cd.State, p: K.Dfs(kd, kd), w: K.Wp(s, kd), h: {Cd.State.run(n, kd, on(s, bs)) == Cd.Step.next{t} : Cd.Step}, g: Same(n, kd, s, bs)) ->
  Und(n, kd, on(s, bs), bs, t):
  (b, x) = g
  under.of(b, n, kd, s, bs, t, p, w, h, x)

# s0: a start on the frames bs, which does what the well formed start s does with none
def under(+n: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, -s0: Cd.Step, +bs: List<&2, Cd.Frame>, +t: Cd.State, p: K.Dfs(kd, kd), w: K.Wp(s, kd), +e: {s0 == on(s, bs) : Cd.Step},
  h: {Cd.State.run(n, kd, s0) == Cd.Step.next{t} : Cd.Step}) -> Und(n, kd, s0, bs, t):
  %Equal.sym(Cd.Step, s0, on(s, bs), e) : Und(n, kd, _, bs, t)
  under.alt(n, kd, s, bs, t, p, w, (%e : {Cd.State.run(n, kd, _) == Cd.Step.next{t} : Cd.Step}; h : {Cd.State.run(n, kd, on(s, bs)) == Cd.Step.next{t} : Cd.Step}), same(n, kd, s, bs))

# Values
# ------

def is_done(s: Cd.Step) -> Type:
  match s:
    case Cd.Step.done{_}:
      Unit
    case _:
      Empty

def done.no(-G: Type, -s: Cd.Step, -v: Cd.Val, h: {s == Cd.Step.done{v} : Cd.Step}, u: is_done(s) -> Empty) -> G:
  Empty.absurd(G, u((%Equal.sym(Cd.Step, s, Cd.Step.done{v}, h) : is_done(_); Unit{} : is_done(s))))

def going(s: Cd.Step) -> Type:
  match s:
    case Cd.Step.done{_}:
      Empty
    case _:
      Unit

# a run that is at r after n steps, and has no value, is there on the frames bs too
def goes(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +bs: List<&2, Cd.Frame>, -r: Cd.Step, u: going(r), h: {Cd.State.run(n, kd, s) == r : Cd.Step}) -> {Cd.State.run(n, kd, on(s, bs)) == on(r, bs) : Cd.Step}:
  match n s:
    case 0n +s0:
      %h : {on(s0, bs) == on(_, bs) : Cd.Step}
      {==}
    case 1n++m Cd.Step.next{Cd.State{+c, +e, +fs}}:
      %Equal.sym(Cd.Step, Cd.State.step(kd, Cd.State{c, e, Up(fs, bs)}), on(Cd.State.step(kd, Cd.State{c, e, fs}), bs), step.on(kd, c, e, fs, bs)) : {Cd.State.run(m, kd, _) == on(r, bs) : Cd.Step}
      goes(m, kd, Cd.State.step(kd, Cd.State{c, e, fs}), bs, r, u, h)
    case 1n+m Cd.Step.done{+w}:
      Empty.absurd({Cd.State.run(1n+m, kd, on(Cd.Step.done{w}, bs)) == on(r, bs) : Cd.Step}, (%Equal.sym(Cd.Step, Cd.Step.done{w}, r, h) : going(_); u : going(Cd.Step.done{w})))
    case 1n+_ Cd.Step.stuck{}:
      %h : {Cd.Step.stuck{} == on(_, bs) : Cd.Step}
      {==}
    case 1n+_ Cd.Step.wrong{}:
      %h : {Cd.Step.wrong{} == on(_, bs) : Cd.Step}
      {==}

# the frames bs get v
def Gets(-n: Nat, -kd: List<&2, Cd.Def>, -s: Cd.Step, -bs: List<&2, Cd.Frame>, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Nat, m => K.P2(K.True(Nat.is_le(m, n)), {Cd.State.run(m, kd, on(s, bs)) == Cd.Step.ret(v, bs) : Cd.Step})>

def gets.next(-n: Nat, +kd: List<&2, Cd.Def>, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +bs: List<&2, Cd.Frame>, -v: Cd.Val, h: Gets(n, kd, Cd.State.step(kd, Cd.State{c, e, fs}), bs, v)) ->
  Gets(1n+n, kd, Cd.Step.next{Cd.State{c, e, fs}}, bs, v):
  (+m, l, r) = h
  (1n+m, l, (%Equal.sym(Cd.Step, Cd.State.step(kd, Cd.State{c, e, Up(fs, bs)}), on(Cd.State.step(kd, Cd.State{c, e, fs}), bs), step.on(kd, c, e, fs, bs)) :
    {Cd.State.run(m, kd, _) == Cd.Step.ret(v, bs) : Cd.Step}; r : {Cd.State.run(1n+m, kd, on(Cd.Step.next{Cd.State{c, e, fs}}, bs)) == Cd.Step.ret(v, bs) : Cd.Step}))

# a run that ends with v gives v to the frames that it is on
def gets(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +bs: List<&2, Cd.Frame>, -v: Cd.Val, h: {Cd.State.run(n, kd, s) == Cd.Step.done{v} : Cd.Step}) -> Gets(n, kd, s, bs, v):
  match n s:
    case 0n Cd.Step.next{+t}:
      done.no(Gets(0n, kd, Cd.Step.next{t}, bs, v), Cd.Step.next{t}, v, h, x => x)
    case 1n++m Cd.Step.next{Cd.State{+c, +e, +fs}}:
      gets.next(m, kd, c, e, fs, bs, v, gets(m, kd, Cd.State.step(kd, Cd.State{c, e, fs}), bs, v, h))
    case 0n Cd.Step.done{+w}:
      (0n, {==}, (%h : {Cd.Step.ret(w, bs) == on(_, bs) : Cd.Step}; {==} : {Cd.Step.ret(w, bs) == Cd.Step.ret(v, bs) : Cd.Step}))
    case 1n+_ Cd.Step.done{+w}:
      (0n, {==}, (%h : {Cd.Step.ret(w, bs) == on(_, bs) : Cd.Step}; {==} : {Cd.Step.ret(w, bs) == Cd.Step.ret(v, bs) : Cd.Step}))
    case 0n Cd.Step.stuck{}:
      done.no(Gets(0n, kd, Cd.Step.stuck{}, bs, v), Cd.Step.stuck{}, v, h, x => x)
    case 1n+m Cd.Step.stuck{}:
      done.no(Gets(1n+m, kd, Cd.Step.stuck{}, bs, v), Cd.Step.stuck{}, v, h, x => x)
    case 0n Cd.Step.wrong{}:
      done.no(Gets(0n, kd, Cd.Step.wrong{}, bs, v), Cd.Step.wrong{}, v, h, x => x)
    case 1n+m Cd.Step.wrong{}:
      done.no(Gets(1n+m, kd, Cd.Step.wrong{}, bs, v), Cd.Step.wrong{}, v, h, x => x)
