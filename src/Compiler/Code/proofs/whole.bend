# Wholes: a run does not tell a pair of the quantity Q2 from one of Q1
# ====================================================================
#
# A step looks at the quantity of a pair only through Quan.is_dead, and builds each
# pair again with its own quantity. So the run of the book with Cd.Def.whole on each
# def is the run of the book, with Quan.whole on each pair of each state.

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd
import ../spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/impl.bend as Nv
import ../../Names/impl.bend as Nm
import ../../../Program/impl.bend as Pg
import ../../../Shared/shared.bend as Sd
import ../../../Eval/impl.bend as El
import ./kinds.bend as K
import ./step.bend as S

# the value v with Quan.whole on each of its pairs, also those of the code of a function
# or a thunk that it holds
def Val.all(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{q, a, b}:
      Cd.Val.tup{Cd.Quan.whole(q), Val.all(a), Val.all(b)}
    case Cd.Val.fun{d, f, vs}:
      Cd.Val.fun{d, Cd.Code.whole(f), Val.all(vs)}
    case Cd.Val.exp{f, vs}:
      Cd.Val.exp{Cd.Code.whole(f), Val.all(vs)}
    case Cd.Val.pap{k, d, vs}:
      Cd.Val.pap{k, d, Val.all(vs)}
    case Cd.Val.con{a, b}:
      Cd.Val.con{Val.all(a), Val.all(b)}
    case v0:
      v0

def Frames.whole(fs: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Cd.Frame{f, vs}, rest}:
      Con{Cd.Frame{Cd.Code.whole(f), Val.all(vs)}, Frames.whole(rest)}

def State.whole(s: Cd.State) -> Cd.State:
  match s:
    case Cd.State{c, e, fs}:
      Cd.State{Cd.Code.whole(c), Val.all(e), Frames.whole(fs)}

def Step.whole(s: Cd.Step) -> Cd.Step:
  match s:
    case Cd.Step.next{t}:
      Cd.Step.next{State.whole(t)}
    case Cd.Step.done{v}:
      Cd.Step.done{Val.all(v)}
    case s0:
      s0

def Defs.whole(ds: List<&2, Cd.Def>) -> List<&2, Cd.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Cd.Def.whole(d), Defs.whole(rest)}


# Tools
# -----

def Mb.all(m: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match m:
    case Some{x}:
      Some{Val.all(x)}
    case None{}:
      None{}

def Df.whole(m: Maybe<&2, Cd.Def>) -> Maybe<&2, Cd.Def>:
  match m:
    case Some{d}:
      Some{Cd.Def.whole(d)}
    case None{}:
      None{}

def dead(q: Bk.Quan) -> {Cd.Quan.is_dead(q) == Cd.Quan.is_dead(Cd.Quan.whole(q)) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def at(e: Cd.Val, i: Nat) -> {Mb.all(Cd.Val.at(e, i)) == Cd.Val.at(Val.all(e), i) : Maybe<&2, Cd.Val>}:
  match e:
    case Cd.Val.con{+a, +b}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          at(b, p)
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

def snoc(e: Cd.Val, +x: Cd.Val) -> {Val.all(Cd.Val.snoc(e, x)) == Cd.Val.snoc(Val.all(e), Val.all(x)) : Cd.Val}:
  match e:
    case Cd.Val.con{+a, +b}:
      %snoc(b, x) : {Cd.Val.con{Val.all(a), Val.all(Cd.Val.snoc(b, x))} == Cd.Val.con{Val.all(a), _} : Cd.Val}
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
    case Cd.Val.nil{}:
      {==}

def append(e: Cd.Val, +vs: Cd.Val) -> {Val.all(Cd.Val.append(e, vs)) == Cd.Val.append(Val.all(e), Val.all(vs)) : Cd.Val}:
  match e:
    case Cd.Val.con{+a, +b}:
      %append(b, vs) : {Cd.Val.con{Val.all(a), Val.all(Cd.Val.append(b, vs))} == Cd.Val.con{Val.all(a), _} : Cd.Val}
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
    case Cd.Val.nil{}:
      {==}

def name(d: Cd.Def) -> {Cd.Def.name(d) == Cd.Def.name(Cd.Def.whole(d)) : List<&2, Word(8n)>}:
  match d:
    case Cd.Def.fun{_, _, _}:
      {==}
    case Cd.Def.run{_, _}:
      {==}

def find.if(hit: Bool, +d: Cd.Def, -rest: Unit -> Maybe<&2, Cd.Def>, -rw: Unit -> Maybe<&2, Cd.Def>, h: {Df.whole(rest(Unit{})) == rw(Unit{}) : Maybe<&2, Cd.Def>}) ->
  {Df.whole(Cd.Def.find.if(hit, d, rest)) == Cd.Def.find.if(hit, Cd.Def.whole(d), rw) : Maybe<&2, Cd.Def>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      h

def find(ds: List<&2, Cd.Def>, +k: List<&2, Word(8n)>) -> {Df.whole(Cd.Def.find(ds, k)) == Cd.Def.find(Defs.whole(ds), k) : Maybe<&2, Cd.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %name(d) : {Df.whole(Cd.Def.find.if(Sd.Name.is_eq(Cd.Def.name(d), k), d, u => Cd.Def.find(rest, k))) == Cd.Def.find.if(Sd.Name.is_eq(_, k), Cd.Def.whole(d), u => Cd.Def.find(Defs.whole(rest), k)) : Maybe<&2, Cd.Def>}
      find.if(Sd.Name.is_eq(Cd.Def.name(d), k), d, u => Cd.Def.find(rest, k), u => Cd.Def.find(Defs.whole(rest), k), find(rest, k))


def glo(m: Maybe<&2, Cd.Def>) -> {Mb.all(Cd.Val.glo(m)) == Cd.Val.glo(Df.whole(m)) : Maybe<&2, Cd.Val>}:
  match m:
    case Some{d}:
      match d:
        case Cd.Def.fun{_, _, _}:
          {==}
        case Cd.Def.run{_, _}:
          {==}
    case None{}:
      {==}

def atom(+ds: List<&2, Cd.Def>, +e: Cd.Val, a: Cd.Atom) -> {Mb.all(Cd.Atom.val(ds, e, a)) == Cd.Atom.val(Defs.whole(ds), Val.all(e), a) : Maybe<&2, Cd.Val>}:
  match a:
    case Cd.Atom.loc{+i}:
      at(e, i)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{+k}:
      %find(ds, k) : {Mb.all(Cd.Val.glo(Cd.Def.find(ds, k))) == Cd.Val.glo(_) : Maybe<&2, Cd.Val>}
      glo(Cd.Def.find(ds, k))
    case Cd.Atom.bad{}:
      {==}

def vals.con(x: Maybe<&2, Cd.Val>, y: Maybe<&2, Cd.Val>) -> {Mb.all(Cd.Atom.vals.con(x, y)) == Cd.Atom.vals.con(Mb.all(x), Mb.all(y)) : Maybe<&2, Cd.Val>}:
  match x:
    case Some{_}:
      match y:
        case Some{_}:
          {==}
        case None{}:
          {==}
    case None{}:
      match y:
        case Some{_}:
          {==}
        case None{}:
          {==}

def vals(+ds: List<&2, Cd.Def>, +e: Cd.Val, as: List<&2, Cd.Atom>) -> {Mb.all(Cd.Atom.vals(ds, e, as)) == Cd.Atom.vals(Defs.whole(ds), Val.all(e), as) : Maybe<&2, Cd.Val>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %atom(ds, e, a) : {Mb.all(Cd.Atom.vals.con(Cd.Atom.val(ds, e, a), Cd.Atom.vals(ds, e, rest))) == Cd.Atom.vals.con(_, Cd.Atom.vals(Defs.whole(ds), Val.all(e), rest)) : Maybe<&2, Cd.Val>}
      %vals(ds, e, rest) : {Mb.all(Cd.Atom.vals.con(Cd.Atom.val(ds, e, a), Cd.Atom.vals(ds, e, rest))) == Cd.Atom.vals.con(Mb.all(Cd.Atom.val(ds, e, a)), _) : Maybe<&2, Cd.Val>}
      vals.con(Cd.Atom.val(ds, e, a), Cd.Atom.vals(ds, e, rest))

def env2(+e: Cd.Val, +a: Cd.Val, +b: Cd.Val) -> {Val.all(Cd.Val.snoc(Cd.Val.snoc(e, a), b)) == Cd.Val.snoc(Cd.Val.snoc(Val.all(e), Val.all(a)), Val.all(b)) : Cd.Val}:
  %snoc(e, a) : {Val.all(Cd.Val.snoc(Cd.Val.snoc(e, a), b)) == Cd.Val.snoc(_, Val.all(b)) : Cd.Val}
  snoc(Cd.Val.snoc(e, a), b)

def env3(+e: Cd.Val, +l: Cd.Val, +a: Cd.Val, +b: Cd.Val) ->
  {Val.all(Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(e, l), a), b)) == Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(Val.all(e), Val.all(l)), Val.all(a)), Val.all(b)) : Cd.Val}:
  %env2(e, l, a) : {Val.all(Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(e, l), a), b)) == Cd.Val.snoc(_, Val.all(b)) : Cd.Val}
  snoc(Cd.Val.snoc(Cd.Val.snoc(e, l), a), b)

def is_data(v: Cd.Val) -> {Cd.Val.is_data(v) == Cd.Val.is_data(Val.all(v)) : Bool}:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      %dead(q) : {Cd.Val.is_data(Cd.Val.tup{q, a, b}) == Bool.and(Bool.or(_, Cd.Val.is_data(Val.all(a))), Cd.Val.is_data(Val.all(b))) : Bool}
      %is_data(a) : {Cd.Val.is_data(Cd.Val.tup{q, a, b}) == Bool.and(Bool.or(Cd.Quan.is_dead(q), _), Cd.Val.is_data(Val.all(b))) : Bool}
      %is_data(b) : {Cd.Val.is_data(Cd.Val.tup{q, a, b}) == Bool.and(Bool.or(Cd.Quan.is_dead(q), Cd.Val.is_data(a)), _) : Bool}
      {==}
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

def is_unit(v: Cd.Val) -> {Cd.Val.is_unit(v) == Cd.Val.is_unit(Val.all(v)) : Bool}:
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

def fields.end(ok: Bool) -> {Mb.all(Cd.Val.fields.end(ok)) == Cd.Val.fields.end(ok) : Maybe<&2, Cd.Val>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def fields.con(dd: Bool, +a: Cd.Val, r: Maybe<&2, Cd.Val>) -> {Mb.all(Cd.Val.fields.con(dd, a, r)) == Cd.Val.fields.con(dd, Val.all(a), Mb.all(r)) : Maybe<&2, Cd.Val>}:
  match dd:
    case False{}:
      match r:
        case Some{_}:
          {==}
        case None{}:
          {==}
    case True{}:
      match r:
        case Some{_}:
          {==}
        case None{}:
          {==}

def fields(n: Nat, +v: Cd.Val) -> {Mb.all(Cd.Val.fields(n, v)) == Cd.Val.fields(n, Val.all(v)) : Maybe<&2, Cd.Val>}:
  match n:
    case 0n:
      %is_unit(v) : {Mb.all(Cd.Val.fields.end(Cd.Val.is_unit(v))) == Cd.Val.fields.end(_) : Maybe<&2, Cd.Val>}
      fields.end(Cd.Val.is_unit(v))
    case 1n++p:
      match v:
        case Cd.Val.tup{+q, +a, +b}:
          %dead(q) : {Mb.all(Cd.Val.fields.con(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b))) == Cd.Val.fields.con(_, Val.all(a), Cd.Val.fields(p, Val.all(b))) : Maybe<&2, Cd.Val>}
          %fields(p, b) : {Mb.all(Cd.Val.fields.con(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b))) == Cd.Val.fields.con(Cd.Quan.is_dead(q), Val.all(a), _) : Maybe<&2, Cd.Val>}
          fields.con(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b))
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

# Steps
# -----

def with1(v: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Step, -g: Cd.Val -> Cd.Step, h: @+x: Cd.Val -> {g(Val.all(x)) == Step.whole(f(x)) : Cd.Step}) ->
  {Cd.Step.with(Mb.all(v), g) == Step.whole(Cd.Step.with(v, f)) : Cd.Step}:
  match v:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def with2(v: Maybe<&2, Cd.Val>, u: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val -> Cd.Step, -g: Cd.Val -> Cd.Val -> Cd.Step,
  h: @+x: Cd.Val -> @+y: Cd.Val -> {g(Val.all(x), Val.all(y)) == Step.whole(f(x, y)) : Cd.Step}) ->
  {Cd.Step.with2(Mb.all(v), Mb.all(u), g) == Step.whole(Cd.Step.with2(v, u, f)) : Cd.Step}:
  match v:
    case Some{+x}:
      match u:
        case Some{+y}:
          h(x, y)
        case None{}:
          {==}
    case None{}:
      match u:
        case Some{_}:
          {==}
        case None{}:
          {==}

def next.snoc(+c: Cd.Code, +e: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.snoc(Val.all(e), Val.all(x)), Frames.whole(fs)}} == Step.whole(Cd.Step.next{Cd.State{c, Cd.Val.snoc(e, x), fs}}) : Cd.Step}:
  %snoc(e, x) : {Cd.Step.next{Cd.State{Cd.Code.whole(c), _, Frames.whole(fs)}} == Step.whole(Cd.Step.next{Cd.State{c, Cd.Val.snoc(e, x), fs}}) : Cd.Step}
  {==}

def ret(+v: Cd.Val, fs: List<&2, Cd.Frame>) -> {Cd.Step.ret(Val.all(v), Frames.whole(fs)) == Step.whole(Cd.Step.ret(v, fs)) : Cd.Step}:
  match fs:
    case Nil{}:
      {==}
    case Con{fr, rest}:
      match fr:
        case Cd.Frame{+f, +vs}:
          next.snoc(f, vs, v, rest)

def lit(v: Cd.Val, +fs: List<&2, Cd.Frame>, h: K.True(Ks.Val.is_const(v))) -> {Cd.Step.lit(Cd.Val.whole(v), Frames.whole(fs)) == Step.whole(Cd.Step.lit(v, fs)) : Cd.Step}:
  match v:
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{+k}:
      ret(Cd.Val.lab{k}, fs)
    case Cd.Val.rfl{}:
      ret(Cd.Val.rfl{}, fs)
    case Cd.Val.opq{}:
      ret(Cd.Val.opq{}, fs)
    case Cd.Val.nil{}:
      ret(Cd.Val.nil{}, fs)
    case Cd.Val.fun{+d, +f, +vs}:
      S.no({Cd.Step.lit(Cd.Val.whole(Cd.Val.fun{d, f, vs}), Frames.whole(fs)) == Step.whole(Cd.Step.lit(Cd.Val.fun{d, f, vs}, fs)) : Cd.Step}, h)
    case Cd.Val.exp{+f, +vs}:
      S.no({Cd.Step.lit(Cd.Val.whole(Cd.Val.exp{f, vs}), Frames.whole(fs)) == Step.whole(Cd.Step.lit(Cd.Val.exp{f, vs}, fs)) : Cd.Step}, h)
    case Cd.Val.pap{+k, +d, +vs}:
      S.no({Cd.Step.lit(Cd.Val.whole(Cd.Val.pap{k, d, vs}), Frames.whole(fs)) == Step.whole(Cd.Step.lit(Cd.Val.pap{k, d, vs}, fs)) : Cd.Step}, h)
    case Cd.Val.con{+a, +b}:
      S.no({Cd.Step.lit(Cd.Val.whole(Cd.Val.con{a, b}), Frames.whole(fs)) == Step.whole(Cd.Step.lit(Cd.Val.con{a, b}, fs)) : Cd.Step}, h)

def eval.tup(dd: Bool, -q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  {Cd.Step.eval.tup(dd, Cd.Quan.whole(q), Val.all(a), Val.all(b), Frames.whole(fs)) == Step.whole(Cd.Step.eval.tup(dd, q, a, b, fs)) : Cd.Step}:
  match dd:
    case True{}:
      {==}
    case False{}:
      {==}

def eval(v: Cd.Val, +fs: List<&2, Cd.Frame>) -> {Cd.Step.eval(Val.all(v), Frames.whole(fs)) == Step.whole(Cd.Step.eval(v, fs)) : Cd.Step}:
  match v:
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.tup{+q, +a, +b}:
      %dead(q) : {Cd.Step.eval.tup(_, Cd.Quan.whole(q), Val.all(a), Val.all(b), Frames.whole(fs)) == Step.whole(Cd.Step.eval(Cd.Val.tup{q, a, b}, fs)) : Cd.Step}
      eval.tup(Cd.Quan.is_dead(q), q, a, b, fs)
    case Cd.Val.lab{+k}:
      ret(Cd.Val.lab{k}, fs)
    case Cd.Val.rfl{}:
      ret(Cd.Val.rfl{}, fs)
    case Cd.Val.opq{}:
      ret(Cd.Val.opq{}, fs)
    case Cd.Val.nil{}:
      ret(Cd.Val.nil{}, fs)
    case Cd.Val.fun{+d, +f, +vs}:
      ret(Cd.Val.fun{d, f, vs}, fs)
    case Cd.Val.pap{+k, +d, +vs}:
      ret(Cd.Val.pap{k, d, vs}, fs)
    case Cd.Val.con{+a, +b}:
      ret(Cd.Val.con{a, b}, fs)

def pass(ok: Bool, -s: Cd.State) -> {Cd.Step.if(ok, State.whole(s)) == Step.whole(Cd.Step.if(ok, s)) : Cd.Step}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def data.if(+v: Cd.Val, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.if(Cd.Val.is_data(Val.all(v)), Cd.State{Cd.Code.whole(c), Val.all(e), Frames.whole(fs)}) == Step.whole(Cd.Step.if(Cd.Val.is_data(v), Cd.State{c, e, fs})) : Cd.Step}:
  %is_data(v) : {Cd.Step.if(_, Cd.State{Cd.Code.whole(c), Val.all(e), Frames.whole(fs)}) == Step.whole(Cd.Step.if(Cd.Val.is_data(v), Cd.State{c, e, fs})) : Cd.Step}
  pass(Cd.Val.is_data(v), Cd.State{c, e, fs})

def jump(d: Maybe<&2, Cd.Def>, -fs: List<&2, Cd.Frame>) -> {Cd.Step.jump(Df.whole(d), Frames.whole(fs)) == Step.whole(Cd.Step.jump(d, fs)) : Cd.Step}:
  match d:
    case Some{x}:
      match x:
        case Cd.Def.run{_, _}:
          {==}
        case Cd.Def.fun{_, _, _}:
          {==}
    case None{}:
      {==}

def call(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -fs: List<&2, Cd.Frame>) -> {Cd.Step.call(Df.whole(d), Val.all(vs), Frames.whole(fs)) == Step.whole(Cd.Step.call(d, vs, fs)) : Cd.Step}:
  match d:
    case Some{x}:
      match x:
        case Cd.Def.fun{_, _, _}:
          {==}
        case Cd.Def.run{_, _}:
          {==}
    case None{}:
      {==}

def app.pap(ok: Bool, +ds: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +vs: Cd.Val, +d: Bool, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.app.pap(ok, Defs.whole(ds), k, Val.all(vs), d, Val.all(x), Frames.whole(fs)) == Step.whole(Cd.Step.app.pap(ok, ds, k, vs, d, x, fs)) : Cd.Step}:
  match ok:
    case True{}:
      +y = {Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}} : Cd.Val}
      %find(ds, k) : {Cd.Step.call(_, Cd.Val.append(Val.all(vs), Val.all(y)), Frames.whole(fs)) == Step.whole(Cd.Step.call(Cd.Def.find(ds, k), Cd.Val.append(vs, y), fs)) : Cd.Step}
      %append(vs, y) : {Cd.Step.call(Df.whole(Cd.Def.find(ds, k)), _, Frames.whole(fs)) == Step.whole(Cd.Step.call(Cd.Def.find(ds, k), Cd.Val.append(vs, y), fs)) : Cd.Step}
      call(Cd.Def.find(ds, k), Cd.Val.append(vs, y), fs)
    case False{}:
      {==}

def app(+ds: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.app(Defs.whole(ds), d, Val.all(f), Val.all(x), Frames.whole(fs)) == Step.whole(Cd.Step.app(ds, d, f, x, fs)) : Cd.Step}:
  match f:
    case Cd.Val.fun{+d2, +g, +vs}:
      %snoc(vs, x) : {Cd.Step.if(Cd.Bool.is_eq(d, d2), Cd.State{Cd.Code.whole(g), _, Frames.whole(fs)}) == Step.whole(Cd.Step.if(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs})) : Cd.Step}
      pass(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs})
    case Cd.Val.pap{+k, +d2, +vs}:
      app.pap(Cd.Bool.is_eq(d, d2), ds, k, vs, d, x, fs)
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

def apply.rest(t: Bool, xs: Cd.Val, -fs: List<&2, Cd.Frame>) -> {Frames.whole(Cd.Step.apply.rest(t, xs, fs)) == Cd.Step.apply.rest(t, Val.all(xs), Frames.whole(fs)) : List<&2, Cd.Frame>}:
  match xs:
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
    case Cd.Val.nil{}:
      {==}

def apply.if(+ds: List<&2, Cd.Def>, dead: Bool, t: Bool, +f: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.apply.if(Defs.whole(ds), dead, t, Val.all(f), Val.all(x), Frames.whole(fs)) == Step.whole(Cd.Step.apply.if(ds, dead, t, f, x, fs)) : Cd.Step}:
  match dead t:
    case True{} _:
      app(ds, True{}, f, x, fs)
    case False{} False{}:
      app(ds, False{}, f, x, fs)
    case False{} True{}:
      {==}

def apply(+ds: List<&2, Cd.Def>, +t: Bool, +f: Cd.Val, xs: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.apply(Defs.whole(ds), t, Val.all(f), Val.all(xs), Frames.whole(fs)) == Step.whole(Cd.Step.apply(ds, t, f, xs, fs)) : Cd.Step}:
  match xs:
    case Cd.Val.nil{}:
      ret(f, fs)
    case Cd.Val.con{a, b}:
      match a:
        case Cd.Val.lab{+q}:
          match b:
            case Cd.Val.con{+x, +more}:
              %apply.rest(t, more, fs) : {Cd.Step.apply.if(Defs.whole(ds), Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, Val.all(f), Val.all(x), _) ==
                Step.whole(Cd.Step.apply.if(ds, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, Cd.Step.apply.rest(t, more, fs))) : Cd.Step}
              apply.if(ds, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, Cd.Step.apply.rest(t, more, fs))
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

def more(v: Cd.Val, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  {Cd.Step.more(Val.all(v), Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.more(v, h, m, e, fs)) : Cd.Step}:
  match v:
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.nil{}:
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

def opens(v: Cd.Val, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.open(Val.all(v), Cd.Code.whole(c), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.open(v, c, e, fs)) : Cd.Step}:
  match v:
    case Cd.Val.con{+a, +b}:
      %env2(e, a, b) : {Cd.Step.next{Cd.State{Cd.Code.whole(c), _, Frames.whole(fs)}} == Step.whole(Cd.Step.next{Cd.State{c, Cd.Val.snoc(Cd.Val.snoc(e, a), b), fs}}) : Cd.Step}
      {==}
    case Cd.Val.nil{}:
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

def split(+d: Bool, v: Cd.Val, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.split(d, Val.all(v), Cd.Code.whole(c), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.split(d, v, c, e, fs)) : Cd.Step}:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      +s = {Cd.State{c, Cd.Val.snoc(Cd.Val.snoc(e, a), b), fs} : Cd.State}
      %dead(q) : {Cd.Step.if(Cd.Bool.is_eq(d, _), Cd.State{Cd.Code.whole(c), Cd.Val.snoc(Cd.Val.snoc(Val.all(e), Val.all(a)), Val.all(b)), Frames.whole(fs)}) ==
        Step.whole(Cd.Step.if(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), s)) : Cd.Step}
      %env2(e, a, b) : {Cd.Step.if(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), Cd.State{Cd.Code.whole(c), _, Frames.whole(fs)}) == Step.whole(Cd.Step.if(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), s)) : Cd.Step}
      pass(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), s)
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def unpair(v: Cd.Val, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.unpair(Val.all(v), Cd.Code.whole(c), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.unpair(v, c, e, fs)) : Cd.Step}:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      +r = {Step.whole(Cd.Step.unpair(Cd.Val.tup{q, a, b}, c, e, fs)) : Cd.Step}
      %dead(q) : {Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(Val.all(e), Cd.Val.lab{Cd.Name.quan(_)}), Val.all(a)), Val.all(b)), Frames.whole(fs)}} == r : Cd.Step}
      %env3(e, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, a, b) : {Cd.Step.next{Cd.State{Cd.Code.whole(c), _, Frames.whole(fs)}} == r : Cd.Step}
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def pick(hit: Bool, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  {Cd.Step.pick(hit, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.pick(hit, h, m, e, fs)) : Cd.Step}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def mat(v: Cd.Val, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.mat(Val.all(v), k, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.mat(v, k, h, m, e, fs)) : Cd.Step}:
  match v:
    case Cd.Val.lab{+j}:
      pick(Sd.Name.is_eq(j, k), h, m, e, fs)
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def case.hit(vs: Maybe<&2, Cd.Val>, +h: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.case.hit(Mb.all(vs), Cd.Code.whole(h), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.case.hit(vs, h, e, fs)) : Cd.Step}:
  match vs:
    case Some{+xs}:
      %append(e, xs) : {Cd.Step.next{Cd.State{Cd.Code.whole(h), _, Frames.whole(fs)}} == Step.whole(Cd.Step.next{Cd.State{h, Cd.Val.append(e, xs), fs}}) : Cd.Step}
      {==}
    case None{}:
      {==}

def case.if(hit: Bool, vs: Maybe<&2, Cd.Val>, +h: Cd.Code, -m: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.case.if(hit, Mb.all(vs), Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.case.if(hit, vs, h, m, e, fs)) : Cd.Step}:
  match hit:
    case True{}:
      case.hit(vs, h, e, fs)
    case False{}:
      {==}

def case.lab(x: Cd.Val, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, Val.all(x), Val.all(t)}, k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) ==
    Step.whole(Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, x, t}, k, n, h, m, e, fs)) : Cd.Step}:
  match x:
    case Cd.Val.lab{+j}:
      %fields(n, t) : {Cd.Step.case.if(Sd.Name.is_eq(j, k), _, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) ==
        Step.whole(Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, e, fs)) : Cd.Step}
      case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, e, fs)
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def case.dead(x: Cd.Val, -t: Cd.Val, -k: List<&2, Word(8n)>, -n: Nat, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  {Cd.Step.case(Cd.Val.tup{Bk.Quan.Q0{}, Val.all(x), Val.all(t)}, k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) ==
    Step.whole(Cd.Step.case(Cd.Val.tup{Bk.Quan.Q0{}, x, t}, k, n, h, m, e, fs)) : Cd.Step}:
  match x:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def cases(v: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.case(Val.all(v), k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.case(v, k, n, h, m, e, fs)) : Cd.Step}:
  match v:
    case Cd.Val.tup{q, +x, +t}:
      match q:
        case Bk.Quan.Q0{}:
          case.dead(x, t, k, n, h, m, e, fs)
        case Bk.Quan.Q1{}:
          case.lab(x, t, k, n, h, m, e, fs)
        case Bk.Quan.Q2{}:
          %S.case.live(x, t, k, n, h, m, e, fs) : {Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, Val.all(x), Val.all(t)}, k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(_) : Cd.Step}
          case.lab(x, t, k, n, h, m, e, fs)
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def rfl(v: Cd.Val, -s: Cd.State) -> {Cd.Step.rfl(Val.all(v), State.whole(s)) == Step.whole(Cd.Step.rfl(v, s)) : Cd.Step}:
  match v:
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def min.of(m: Maybe<Bk.Term>, +fs: List<&2, Cd.Frame>) -> {Cd.Step.min.of(m, Frames.whole(fs)) == Step.whole(Cd.Step.min.of(m, fs)) : Cd.Step}:
  match m:
    case Some{t}:
      match t:
        case Bk.Term.Lab{+k}:
          ret(Cd.Val.lab{k}, fs)
        case Bk.Term.Var{_}:
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, _}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, _, _}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, _, _}:
          {==}
        case Bk.Term.Tup{_, _, _}:
          {==}
        case Bk.Term.Prj{_}:
          {==}
        case Bk.Term.Enu{_}:
          {==}
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
    case None{}:
      {==}

def min(a: Cd.Val, b: Cd.Val, +fs: List<&2, Cd.Frame>) -> {Cd.Step.min(Val.all(a), Val.all(b), Frames.whole(fs)) == Step.whole(Cd.Step.min(a, b, fs)) : Cd.Step}:
  match a:
    case Cd.Val.lab{+i}:
      match b:
        case Cd.Val.lab{+j}:
          min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), fs)
        case Cd.Val.nil{}:
          {==}
        case Cd.Val.tup{_, _, _}:
          {==}
        case Cd.Val.rfl{}:
          {==}
        case Cd.Val.opq{}:
          {==}
        case Cd.Val.con{_, _}:
          {==}
        case Cd.Val.fun{_, _, _}:
          {==}
        case Cd.Val.exp{_, _}:
          {==}
        case Cd.Val.pap{_, _, _}:
          {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

# O1: a step of the whole book from the whole state is the whole of the step. f: the state
# is fine (Ks.code.fine), so that a constant is Data, where Cd.Val.whole is Val.all
def step.whole(+ds: List<&2, Cd.Def>, +s: Cd.State, f: {Ks.State.is_fine(ds, s) == True{} : Bool}) ->
  {Cd.State.step(Defs.whole(ds), State.whole(s)) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}:
  match s:
    case Cd.State{c, +e, +fs}:
      match c:
        case Cd.Code.ret{+a}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.ret(v, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.ret{a}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.ret(v, fs), v => Cd.Step.ret(v, Frames.whole(fs)), +v => ret(v, fs))
        case Cd.Code.lit{v}:
          lit(v, fs, f)
        case Cd.Code.eval{+a}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.eval(v, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.eval{a}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.eval(v, fs), v => Cd.Step.eval(v, Frames.whole(fs)), +v => eval(v, fs))
        case Cd.Code.app{+d, +f2, +x}:
          %atom(ds, e, f2) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), x), g => y => Cd.Step.app(Defs.whole(ds), d, g, y, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.app{d, f2, x}, e, fs})) : Cd.Step}
          %atom(ds, e, x) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, f2)), _, g => y => Cd.Step.app(Defs.whole(ds), d, g, y, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.app{d, f2, x}, e, fs})) : Cd.Step}
          with2(Cd.Atom.val(ds, e, f2), Cd.Atom.val(ds, e, x), g => y => Cd.Step.app(ds, d, g, y, fs), g => y => Cd.Step.app(Defs.whole(ds), d, g, y, Frames.whole(fs)), +g => +y => app(ds, d, g, y, fs))
        case Cd.Code.apply{+t, +f2, +p}:
          %atom(ds, e, f2) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), p), g => xs => Cd.Step.apply(Defs.whole(ds), t, g, xs, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.apply{t, f2, p}, e, fs})) : Cd.Step}
          %atom(ds, e, p) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, f2)), _, g => xs => Cd.Step.apply(Defs.whole(ds), t, g, xs, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.apply{t, f2, p}, e, fs})) : Cd.Step}
          with2(Cd.Atom.val(ds, e, f2), Cd.Atom.val(ds, e, p), g => xs => Cd.Step.apply(ds, t, g, xs, fs), g => xs => Cd.Step.apply(Defs.whole(ds), t, g, xs, Frames.whole(fs)), +g => +xs => apply(ds, t, g, xs, fs))
        case Cd.Code.call{+k, +as}:
          %find(ds, k) : {Cd.Step.with(Cd.Atom.vals(Defs.whole(ds), Val.all(e), as), vs => Cd.Step.call(_, vs, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.call{k, as}, e, fs})) : Cd.Step}
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.call(Df.whole(Cd.Def.find(ds, k)), vs, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.call{k, as}, e, fs})) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.call(Cd.Def.find(ds, k), vs, fs), vs => Cd.Step.call(Df.whole(Cd.Def.find(ds, k)), vs, Frames.whole(fs)), +vs => call(Cd.Def.find(ds, k), vs, fs))
        case Cd.Code.jump{+k}:
          %find(ds, k) : {Cd.Step.jump(_, Frames.whole(fs)) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.jump{k}, e, fs})) : Cd.Step}
          jump(Cd.Def.find(ds, k), fs)
        case Cd.Code.push{+f2, +as, +c2}:
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Val.all(e), Con{Cd.Frame{Cd.Code.whole(f2), vs}, Frames.whole(fs)}}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.push{f2, as, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, e, Con{Cd.Frame{f2, vs}, fs}}}, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Val.all(e), Con{Cd.Frame{Cd.Code.whole(f2), vs}, Frames.whole(fs)}}}, +vs => {==})
        case Cd.Code.tup{+q, +a, +b, +c2}:
          %atom(ds, e, a) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), b), x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.tup{Cd.Quan.whole(q), x, y}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.tup{q, a, b, c2}, e, fs})) : Cd.Step}
          %atom(ds, e, b) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, a)), _, x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.tup{Cd.Quan.whole(q), x, y}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.tup{q, a, b, c2}, e, fs})) : Cd.Step}
          with2(Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}}, x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.tup{Cd.Quan.whole(q), x, y}), Frames.whole(fs)}}, +x => +y => next.snoc(c2, e, Cd.Val.tup{q, x, y}, fs))
        case Cd.Code.con{+a, +b, +c2}:
          %atom(ds, e, a) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), b), x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.con{x, y}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.con{a, b, c2}, e, fs})) : Cd.Step}
          %atom(ds, e, b) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, a)), _, x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.con{x, y}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.con{a, b, c2}, e, fs})) : Cd.Step}
          with2(Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}}, x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.con{x, y}), Frames.whole(fs)}}, +x => +y => next.snoc(c2, e, Cd.Val.con{x, y}, fs))
        case Cd.Code.clo{+d, +f2, +as, +c2}:
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.fun{d, Cd.Code.whole(f2), vs}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.clo{d, f2, as, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f2, vs}), fs}}, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.fun{d, Cd.Code.whole(f2), vs}), Frames.whole(fs)}}, +vs => next.snoc(c2, e, Cd.Val.fun{d, f2, vs}, fs))
        case Cd.Code.exp{+f2, +as, +c2}:
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.exp{Cd.Code.whole(f2), vs}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.exp{f2, as, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f2, vs}), fs}}, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.exp{Cd.Code.whole(f2), vs}), Frames.whole(fs)}}, +vs => next.snoc(c2, e, Cd.Val.exp{f2, vs}, fs))
        case Cd.Code.pap{+k, +d, +a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, xs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.pap{k, d, xs}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.pap{k, d, a, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), xs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, xs}), fs}}, xs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.pap{k, d, xs}), Frames.whole(fs)}}, +xs => next.snoc(c2, e, Cd.Val.pap{k, d, xs}, fs))
        case Cd.Code.open{+a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.open(v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.open{a, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.open(v, c2, e, fs), v => Cd.Step.open(v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)), +v => opens(v, c2, e, fs))
        case Cd.Code.split{+d, +a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.split(d, v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.split{d, a, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.split(d, v, c2, e, fs), v => Cd.Step.split(d, v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)), +v => split(d, v, c2, e, fs))
        case Cd.Code.unpair{+a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.unpair(v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.unpair{a, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.unpair(v, c2, e, fs), v => Cd.Step.unpair(v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)), +v => unpair(v, c2, e, fs))
        case Cd.Code.data{+a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)})) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.data{a, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)}), +v => data.if(v, c2, e, fs))
        case Cd.Code.mat{+a, +k, +h, +m}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.mat(v, k, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.mat{a, k, h, m}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.mat(v, k, h, m, e, fs), v => Cd.Step.mat(v, k, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)), +v => mat(v, k, h, m, e, fs))
        case Cd.Code.case{+a, +k, +n, +h, +m}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.case(v, k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.case{a, k, n, h, m}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.case(v, k, n, h, m, e, fs), v => Cd.Step.case(v, k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)), +v => cases(v, k, n, h, m, e, fs))
        case Cd.Code.rfl{+a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.rfl(v, Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)})) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.rfl{a, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), v => Cd.Step.rfl(v, Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)}), +v => rfl(v, Cd.State{c2, e, fs}))
        case Cd.Code.min{+a, +b}:
          %atom(ds, e, a) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), b), x => y => Cd.Step.min(x, y, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.min{a, b}, e, fs})) : Cd.Step}
          %atom(ds, e, b) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, a)), _, x => y => Cd.Step.min(x, y, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.min{a, b}, e, fs})) : Cd.Step}
          with2(Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.min(x, y, fs), x => y => Cd.Step.min(x, y, Frames.whole(fs)), +x => +y => min(x, y, fs))
        case Cd.Code.cut{+as, +c2}:
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), vs, Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.cut{as, c2}, e, fs})) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, vs, fs}}, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), vs, Frames.whole(fs)}}, +vs => {==})
        case Cd.Code.more{+a, +h, +m}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.more(v, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.more{a, h, m}, e, fs})) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.more(v, h, m, e, fs), v => Cd.Step.more(v, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)), +v => more(v, h, m, e, fs))
        case Cd.Code.stuck{}:
          {==}


# Fine states
# -----------

def or2(-a: Bool, -b: Bool, -c: Bool, -d: Bool, h: {a == c : Bool}, g: {b == d : Bool}) -> {Bool.or(a, b) == Bool.or(c, d) : Bool}:
  %h : {Bool.or(a, b) == Bool.or(_, d) : Bool}
  %g : {Bool.or(a, b) == Bool.or(a, _) : Bool}
  {==}

def and2(-a: Bool, -b: Bool, -c: Bool, -d: Bool, h: {a == c : Bool}, g: {b == d : Bool}) -> {Bool.and(a, b) == Bool.and(c, d) : Bool}:
  %h : {Bool.and(a, b) == Bool.and(_, d) : Bool}
  %g : {Bool.and(a, b) == Bool.and(a, _) : Bool}
  {==}

def holds(m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Bool, h: @+x: Cd.Val -> {f(Val.all(x)) == f(x) : Bool}) -> {Ks.Maybe.holds(Mb.all(m), f) == Ks.Maybe.holds(m, f) : Bool}:
  match m:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def is_term(v: Cd.Val) -> {Ks.Val.is_term(Val.all(v)) == Ks.Val.is_term(v) : Bool}:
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

def is_list(v: Cd.Val) -> {Ks.Val.is_list(Val.all(v)) == Ks.Val.is_list(v) : Bool}:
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

def are_terms(v: Cd.Val) -> {Ks.Val.are_terms(Val.all(v)) == Ks.Val.are_terms(v) : Bool}:
  match v:
    case Cd.Val.con{+a, +b}:
      and2(Ks.Val.is_term(Val.all(a)), Ks.Val.are_terms(Val.all(b)), Ks.Val.is_term(a), Ks.Val.are_terms(b), is_term(a), are_terms(b))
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

def is_const(v: Cd.Val) -> {Ks.Val.is_const(Cd.Val.whole(v)) == Ks.Val.is_const(v) : Bool}:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      and2(Ks.Val.is_const(Cd.Val.whole(a)), Ks.Val.is_const(Cd.Val.whole(b)), Ks.Val.is_const(a), Ks.Val.is_const(b), is_const(a), is_const(b))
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

def term.a(+ds: List<&2, Cd.Def>, +e: Cd.Val, +a: Cd.Atom) -> {Ks.Atom.is_term(Defs.whole(ds), Val.all(e), a) == Ks.Atom.is_term(ds, e, a) : Bool}:
  %atom(ds, e, a) : {Ks.Maybe.holds(_, v => Ks.Val.is_term(v)) == Ks.Atom.is_term(ds, e, a) : Bool}
  holds(Cd.Atom.val(ds, e, a), v => Ks.Val.is_term(v), +x => is_term(x))

def list.a(+ds: List<&2, Cd.Def>, +e: Cd.Val, +a: Cd.Atom) -> {Ks.Atom.is_list(Defs.whole(ds), Val.all(e), a) == Ks.Atom.is_list(ds, e, a) : Bool}:
  %atom(ds, e, a) : {Ks.Maybe.holds(_, v => Ks.Val.is_list(v)) == Ks.Atom.is_list(ds, e, a) : Bool}
  holds(Cd.Atom.val(ds, e, a), v => Ks.Val.is_list(v), +x => is_list(x))

def terms.a(+ds: List<&2, Cd.Def>, +e: Cd.Val, +a: Cd.Atom) -> {Ks.Atom.are_terms(Defs.whole(ds), Val.all(e), a) == Ks.Atom.are_terms(ds, e, a) : Bool}:
  %atom(ds, e, a) : {Ks.Maybe.holds(_, v => Ks.Val.are_terms(v)) == Ks.Atom.are_terms(ds, e, a) : Bool}
  holds(Cd.Atom.val(ds, e, a), v => Ks.Val.are_terms(v), +x => are_terms(x))

def terms.as(+ds: List<&2, Cd.Def>, +e: Cd.Val, +as: List<&2, Cd.Atom>) ->
  {Ks.Maybe.holds(Cd.Atom.vals(Defs.whole(ds), Val.all(e), as), v => Ks.Val.are_terms(v)) == Ks.Maybe.holds(Cd.Atom.vals(ds, e, as), v => Ks.Val.are_terms(v)) : Bool}:
  %vals(ds, e, as) : {Ks.Maybe.holds(_, v => Ks.Val.are_terms(v)) == Ks.Maybe.holds(Cd.Atom.vals(ds, e, as), v => Ks.Val.are_terms(v)) : Bool}
  holds(Cd.Atom.vals(ds, e, as), v => Ks.Val.are_terms(v), +x => are_terms(x))

def wait(fs: List<&2, Cd.Frame>) -> {Ks.Frames.wait(Frames.whole(fs)) == Ks.Frames.wait(fs) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{fr, _}:
      match fr:
        case Cd.Frame{_, _}:
          {==}

# O2: the whole state is fine just when the state is
def fine.whole(+ds: List<&2, Cd.Def>, +s: Cd.State) ->
  {Ks.State.is_fine(Defs.whole(ds), State.whole(s)) == Ks.State.is_fine(ds, s) : Bool}:
  match s:
    case Cd.State{c, +e, +fs}:
      match c:
        case Cd.Code.ret{+a}:
          or2(Ks.Atom.is_term(Defs.whole(ds), Val.all(e), a), Bool.and(Ks.Frames.wait(Frames.whole(fs)), Ks.Atom.are_terms(Defs.whole(ds), Val.all(e), a)), Ks.Atom.is_term(ds, e, a), Bool.and(Ks.Frames.wait(fs), Ks.Atom.are_terms(ds, e, a)), term.a(ds, e, a), and2(Ks.Frames.wait(Frames.whole(fs)), Ks.Atom.are_terms(Defs.whole(ds), Val.all(e), a), Ks.Frames.wait(fs), Ks.Atom.are_terms(ds, e, a), wait(fs), terms.a(ds, e, a)))
        case Cd.Code.lit{+v}:
          is_const(v)
        case Cd.Code.eval{+a}:
          term.a(ds, e, a)
        case Cd.Code.app{_, +f, +x}:
          and2(Ks.Atom.is_term(Defs.whole(ds), Val.all(e), f), Ks.Atom.is_term(Defs.whole(ds), Val.all(e), x), Ks.Atom.is_term(ds, e, f), Ks.Atom.is_term(ds, e, x), term.a(ds, e, f), term.a(ds, e, x))
        case Cd.Code.apply{_, +f, +p}:
          and2(Ks.Atom.is_term(Defs.whole(ds), Val.all(e), f), Ks.Atom.are_terms(Defs.whole(ds), Val.all(e), p), Ks.Atom.is_term(ds, e, f), Ks.Atom.are_terms(ds, e, p), term.a(ds, e, f), terms.a(ds, e, p))
        case Cd.Code.call{_, +as}:
          terms.as(ds, e, as)
        case Cd.Code.tup{_, +a, +b, _}:
          and2(Ks.Atom.is_term(Defs.whole(ds), Val.all(e), a), Ks.Atom.is_term(Defs.whole(ds), Val.all(e), b), Ks.Atom.is_term(ds, e, a), Ks.Atom.is_term(ds, e, b), term.a(ds, e, a), term.a(ds, e, b))
        case Cd.Code.con{+a, +b, _}:
          and2(Ks.Atom.is_term(Defs.whole(ds), Val.all(e), a), Ks.Atom.is_list(Defs.whole(ds), Val.all(e), b), Ks.Atom.is_term(ds, e, a), Ks.Atom.is_list(ds, e, b), term.a(ds, e, a), list.a(ds, e, b))
        case Cd.Code.pap{_, _, +a, _}:
          terms.a(ds, e, a)
        case Cd.Code.open{+a, _}:
          list.a(ds, e, a)
        case Cd.Code.split{_, +a, _}:
          term.a(ds, e, a)
        case Cd.Code.unpair{+a, _}:
          term.a(ds, e, a)
        case Cd.Code.data{+a, _}:
          term.a(ds, e, a)
        case Cd.Code.mat{+a, _, _, _}:
          term.a(ds, e, a)
        case Cd.Code.case{+a, _, _, _, _}:
          term.a(ds, e, a)
        case Cd.Code.rfl{+a, _}:
          term.a(ds, e, a)
        case Cd.Code.min{+a, +b}:
          and2(Ks.Atom.is_term(Defs.whole(ds), Val.all(e), a), Ks.Atom.is_term(Defs.whole(ds), Val.all(e), b), Ks.Atom.is_term(ds, e, a), Ks.Atom.is_term(ds, e, b), term.a(ds, e, a), term.a(ds, e, b))
        case Cd.Code.more{+a, _, _}:
          list.a(ds, e, a)
        case Cd.Code.jump{_}:
          {==}
        case Cd.Code.push{_, _, _}:
          {==}
        case Cd.Code.clo{_, _, _, _}:
          {==}
        case Cd.Code.exp{_, _, _}:
          {==}
        case Cd.Code.cut{_, _}:
          {==}
        case Cd.Code.stuck{}:
          {==}


# Words
# -----

def vwords.list(b: Cd.Val, -n: Nat, -r: Nat) -> {Sp.List.words(Val.all(b), n, r) == Sp.List.words(b, n, r) : Nat}:
  match b:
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

def vwords.entry(a: Cd.Val, -n: Nat, -r: Nat) -> {Sp.Entry.words(Val.all(a), n, r) == Sp.Entry.words(a, n, r) : Nat}:
  match a:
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

def vwords(v: Cd.Val, env: Bool) -> {Sp.Val.words(Val.all(v), env) == Sp.Val.words(v, env) : Nat}:
  match v:
    case Cd.Val.tup{_, +a, +b}:
      %vwords(a, False{}) : {2n+Nat.add(Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), False{})) == 2n+Nat.add(_, Sp.Val.words(b, False{})) : Nat}
      %vwords(b, False{}) : {2n+Nat.add(Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), False{})) == 2n+Nat.add(Sp.Val.words(Val.all(a), False{}), _) : Nat}
      {==}
    case Cd.Val.fun{_, _, +vs}:
      %vwords(vs, True{}) : {Sp.Cell.words(Sp.Val.words(Val.all(vs), True{})) == Sp.Cell.words(_) : Nat}
      {==}
    case Cd.Val.exp{_, +vs}:
      %vwords(vs, True{}) : {Sp.Cell.words(Sp.Val.words(Val.all(vs), True{})) == Sp.Cell.words(_) : Nat}
      {==}
    case Cd.Val.pap{_, _, +vs}:
      %vwords(vs, False{}) : {Sp.List.words(Val.all(vs), 0n, Sp.Val.words(Val.all(vs), False{})) == Sp.List.words(vs, 0n, _) : Nat}
      vwords.list(vs, 0n, Sp.Val.words(Val.all(vs), False{}))
    case Cd.Val.con{+a, +b}:
      match env:
        case True{}:
          %vwords(a, False{}) : {Sp.Entry.words(Val.all(a), Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), True{})) == Sp.Entry.words(a, _, Sp.Val.words(b, True{})) : Nat}
          %vwords(b, True{}) : {Sp.Entry.words(Val.all(a), Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), True{})) == Sp.Entry.words(a, Sp.Val.words(Val.all(a), False{}), _) : Nat}
          vwords.entry(a, Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), True{}))
        case False{}:
          %vwords(a, False{}) : {Sp.List.words(Val.all(b), Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), False{})) == Sp.List.words(b, _, Sp.Val.words(b, False{})) : Nat}
          %vwords(b, False{}) : {Sp.List.words(Val.all(b), Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), False{})) == Sp.List.words(b, Sp.Val.words(Val.all(a), False{}), _) : Nat}
          vwords.list(b, Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), False{}))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.nil{}:
      {==}

def cwords.list(b: Cd.Val, -n: Nat, -r: Nat) -> {Sp.List.words(Cd.Val.whole(b), n, r) == Sp.List.words(b, n, r) : Nat}:
  match b:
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

def cwords.entry(a: Cd.Val, -n: Nat, -r: Nat) -> {Sp.Entry.words(Cd.Val.whole(a), n, r) == Sp.Entry.words(a, n, r) : Nat}:
  match a:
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

def cwords(v: Cd.Val, env: Bool) -> {Sp.Val.words(Cd.Val.whole(v), env) == Sp.Val.words(v, env) : Nat}:
  match v:
    case Cd.Val.tup{_, +a, +b}:
      %cwords(a, False{}) : {2n+Nat.add(Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), False{})) == 2n+Nat.add(_, Sp.Val.words(b, False{})) : Nat}
      %cwords(b, False{}) : {2n+Nat.add(Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), False{})) == 2n+Nat.add(Sp.Val.words(Cd.Val.whole(a), False{}), _) : Nat}
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.con{+a, +b}:
      match env:
        case True{}:
          %cwords(a, False{}) : {Sp.Entry.words(Cd.Val.whole(a), Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), True{})) == Sp.Entry.words(a, _, Sp.Val.words(b, True{})) : Nat}
          %cwords(b, True{}) : {Sp.Entry.words(Cd.Val.whole(a), Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), True{})) == Sp.Entry.words(a, Sp.Val.words(Cd.Val.whole(a), False{}), _) : Nat}
          cwords.entry(a, Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), True{}))
        case False{}:
          %cwords(a, False{}) : {Sp.List.words(Cd.Val.whole(b), Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), False{})) == Sp.List.words(b, _, Sp.Val.words(b, False{})) : Nat}
          %cwords(b, False{}) : {Sp.List.words(Cd.Val.whole(b), Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), False{})) == Sp.List.words(b, Sp.Val.words(Cd.Val.whole(a), False{}), _) : Nat}
          cwords.list(b, Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), False{}))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.nil{}:
      {==}

def mwords(m: Maybe<&2, Cd.Val>) -> {Sp.Maybe.words(Mb.all(m)) == Sp.Maybe.words(m) : Nat}:
  match m:
    case Some{x}:
      vwords(x, False{})
    case None{}:
      {==}

def fwords(fs: List<&2, Cd.Frame>) -> {Sp.Frames.words(Frames.whole(fs)) == Sp.Frames.words(fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{fr, rest}:
      match fr:
        case Cd.Frame{_, +vs}:
          %vwords(vs, True{}) : {2n+Nat.add(Sp.Val.words(Val.all(vs), True{}), Sp.Frames.words(Frames.whole(rest))) == 2n+Nat.add(_, Sp.Frames.words(rest)) : Nat}
          %fwords(rest) : {2n+Nat.add(Sp.Val.words(Val.all(vs), True{}), Sp.Frames.words(Frames.whole(rest))) == 2n+Nat.add(Sp.Val.words(Val.all(vs), True{}), _) : Nat}
          {==}

def awords(+ds: List<&2, Cd.Def>, +e: Cd.Val, +a: Cd.Atom) -> {Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), a)) == Sp.Maybe.words(Cd.Atom.val(ds, e, a)) : Nat}:
  %atom(ds, e, a) : {Sp.Maybe.words(_) == Sp.Maybe.words(Cd.Atom.val(ds, e, a)) : Nat}
  mwords(Cd.Atom.val(ds, e, a))

def aswords(+ds: List<&2, Cd.Def>, +e: Cd.Val, +as: List<&2, Cd.Atom>) -> {Sp.Maybe.words(Cd.Atom.vals(Defs.whole(ds), Val.all(e), as)) == Sp.Maybe.words(Cd.Atom.vals(ds, e, as)) : Nat}:
  %vals(ds, e, as) : {Sp.Maybe.words(_) == Sp.Maybe.words(Cd.Atom.vals(ds, e, as)) : Nat}
  mwords(Cd.Atom.vals(ds, e, as))

def add2(-a: Nat, -b: Nat, -c: Nat, -d: Nat, h: {a == c : Nat}, g: {b == d : Nat}) -> {Nat.add(a, b) == Nat.add(c, d) : Nat}:
  %h : {Nat.add(a, b) == Nat.add(_, d) : Nat}
  %g : {Nat.add(a, b) == Nat.add(a, _) : Nat}
  {==}

def some(-a: Nat, -b: Nat, h: {a == b : Nat}) -> {Some{a} == Some{b} : Maybe<&2, Nat>}:
  %h : {Some{a} == Some{_} : Maybe<&2, Nat>}
  {==}

# O2': and holds as many words (Sp.naive.memory)
def words.whole(+ds: List<&2, Cd.Def>, +s: Cd.State) ->
  {Sp.State.words(Defs.whole(ds), State.whole(s)) == Sp.State.words(ds, s) : Maybe<&2, Nat>}:
  match s:
    case Cd.State{c, +e, +fs}:
      match c:
        case Cd.Code.ret{+a}:
          some(Nat.add(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), a)), Sp.Frames.words(Frames.whole(fs))), Nat.add(Sp.Maybe.words(Cd.Atom.val(ds, e, a)), Sp.Frames.words(fs)), add2(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), a)), Sp.Frames.words(Frames.whole(fs)), Sp.Maybe.words(Cd.Atom.val(ds, e, a)), Sp.Frames.words(fs), awords(ds, e, a), fwords(fs)))
        case Cd.Code.lit{+v}:
          some(Nat.add(Sp.Val.words(Cd.Val.whole(v), False{}), Sp.Frames.words(Frames.whole(fs))), Nat.add(Sp.Val.words(v, False{}), Sp.Frames.words(fs)), add2(Sp.Val.words(Cd.Val.whole(v), False{}), Sp.Frames.words(Frames.whole(fs)), Sp.Val.words(v, False{}), Sp.Frames.words(fs), cwords(v, False{}), fwords(fs)))
        case Cd.Code.eval{+a}:
          some(Nat.add(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), a)), Sp.Frames.words(Frames.whole(fs))), Nat.add(Sp.Maybe.words(Cd.Atom.val(ds, e, a)), Sp.Frames.words(fs)), add2(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), a)), Sp.Frames.words(Frames.whole(fs)), Sp.Maybe.words(Cd.Atom.val(ds, e, a)), Sp.Frames.words(fs), awords(ds, e, a), fwords(fs)))
        case Cd.Code.app{_, +f, +x}:
          some(Nat.add(Nat.add(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), f)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), x))), Sp.Frames.words(Frames.whole(fs))), Nat.add(Nat.add(Sp.Maybe.words(Cd.Atom.val(ds, e, f)), Sp.Maybe.words(Cd.Atom.val(ds, e, x))), Sp.Frames.words(fs)), add2(Nat.add(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), f)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), x))), Sp.Frames.words(Frames.whole(fs)), Nat.add(Sp.Maybe.words(Cd.Atom.val(ds, e, f)), Sp.Maybe.words(Cd.Atom.val(ds, e, x))), Sp.Frames.words(fs), add2(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), f)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), x)), Sp.Maybe.words(Cd.Atom.val(ds, e, f)), Sp.Maybe.words(Cd.Atom.val(ds, e, x)), awords(ds, e, f), awords(ds, e, x)), fwords(fs)))
        case Cd.Code.apply{_, +f, +p}:
          some(Nat.add(Nat.add(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), f)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), p))), Sp.Frames.words(Frames.whole(fs))), Nat.add(Nat.add(Sp.Maybe.words(Cd.Atom.val(ds, e, f)), Sp.Maybe.words(Cd.Atom.val(ds, e, p))), Sp.Frames.words(fs)), add2(Nat.add(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), f)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), p))), Sp.Frames.words(Frames.whole(fs)), Nat.add(Sp.Maybe.words(Cd.Atom.val(ds, e, f)), Sp.Maybe.words(Cd.Atom.val(ds, e, p))), Sp.Frames.words(fs), add2(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), f)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), p)), Sp.Maybe.words(Cd.Atom.val(ds, e, f)), Sp.Maybe.words(Cd.Atom.val(ds, e, p)), awords(ds, e, f), awords(ds, e, p)), fwords(fs)))
        case Cd.Code.min{+a, +b}:
          some(Nat.add(Nat.add(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), a)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), b))), Sp.Frames.words(Frames.whole(fs))), Nat.add(Nat.add(Sp.Maybe.words(Cd.Atom.val(ds, e, a)), Sp.Maybe.words(Cd.Atom.val(ds, e, b))), Sp.Frames.words(fs)), add2(Nat.add(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), a)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), b))), Sp.Frames.words(Frames.whole(fs)), Nat.add(Sp.Maybe.words(Cd.Atom.val(ds, e, a)), Sp.Maybe.words(Cd.Atom.val(ds, e, b))), Sp.Frames.words(fs), add2(Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), a)), Sp.Maybe.words(Cd.Atom.val(Defs.whole(ds), Val.all(e), b)), Sp.Maybe.words(Cd.Atom.val(ds, e, a)), Sp.Maybe.words(Cd.Atom.val(ds, e, b)), awords(ds, e, a), awords(ds, e, b)), fwords(fs)))
        case Cd.Code.call{_, +as}:
          some(Nat.add(Sp.Maybe.words(Cd.Atom.vals(Defs.whole(ds), Val.all(e), as)), Sp.Frames.words(Frames.whole(fs))), Nat.add(Sp.Maybe.words(Cd.Atom.vals(ds, e, as)), Sp.Frames.words(fs)), add2(Sp.Maybe.words(Cd.Atom.vals(Defs.whole(ds), Val.all(e), as)), Sp.Frames.words(Frames.whole(fs)), Sp.Maybe.words(Cd.Atom.vals(ds, e, as)), Sp.Frames.words(fs), aswords(ds, e, as), fwords(fs)))
        case Cd.Code.jump{_}:
          some(Sp.Frames.words(Frames.whole(fs)), Sp.Frames.words(fs), fwords(fs))
        case Cd.Code.push{_, _, _}:
          {==}
        case Cd.Code.tup{_, _, _, _}:
          {==}
        case Cd.Code.con{_, _, _}:
          {==}
        case Cd.Code.clo{_, _, _, _}:
          {==}
        case Cd.Code.exp{_, _, _}:
          {==}
        case Cd.Code.pap{_, _, _, _}:
          {==}
        case Cd.Code.open{_, _}:
          {==}
        case Cd.Code.split{_, _, _}:
          {==}
        case Cd.Code.unpair{_, _}:
          {==}
        case Cd.Code.data{_, _}:
          {==}
        case Cd.Code.mat{_, _, _, _}:
          {==}
        case Cd.Code.case{_, _, _, _, _}:
          {==}
        case Cd.Code.rfl{_, _}:
          {==}
        case Cd.Code.cut{_, _}:
          {==}
        case Cd.Code.more{_, _, _}:
          {==}
        case Cd.Code.stuck{}:
          {==}


# Bytes
# -----

# t with Quan.whole on each of its pairs
def Term.whole(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{Cd.Quan.whole(q), Term.whole(a), Term.whole(b)}
    case t0:
      t0

def term.of(v: Cd.Val) -> {Term.whole(Sp.Term.of(v)) == Sp.Term.of(Val.all(v)) : Bk.Term}:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      %term.of(a) : {Bk.Term.Tup{Cd.Quan.whole(q), Term.whole(Sp.Term.of(a)), Term.whole(Sp.Term.of(b))} == Bk.Term.Tup{Cd.Quan.whole(q), _, Sp.Term.of(Val.all(b))} : Bk.Term}
      %term.of(b) : {Bk.Term.Tup{Cd.Quan.whole(q), Term.whole(Sp.Term.of(a)), Term.whole(Sp.Term.of(b))} == Bk.Term.Tup{Cd.Quan.whole(q), Term.whole(Sp.Term.of(a)), _} : Bk.Term}
      {==}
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

# m2 has what m1 has, if m1 has something
def Le(-A: Data, m1: Maybe<&2, A>, -m2: Maybe<&2, A>) -> Data:
  match m1:
    case Some{x}:
      {m2 == Some{x} : Maybe<&2, A>}
    case None{}:
      Unit

def le.refl(-A: Data, m: Maybe<&2, A>) -> Le(A, m, m):
  match m:
    case Some{_}:
      {==}
    case None{}:
      Unit{}

def some.is(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def le.some(-A: Data, m1: Maybe<&2, A>, -m2: Maybe<&2, A>, -o: A, h: {m1 == Some{o} : Maybe<&2, A>}, l: Le(A, m1, m2)) -> {m2 == Some{o} : Maybe<&2, A>}:
  match m1:
    case Some{+x}:
      %Equal.sym(Maybe<&2, A>, m2, Some{x}, l) : {_ == Some{o} : Maybe<&2, A>}
      h
    case None{}:
      Empty.absurd({m2 == Some{o} : Maybe<&2, A>}, (%Equal.sym(Maybe<&2, A>, None{}, Some{o}, h) : some.is(A, _); Unit{} : Empty))

def unword.con(-p: Nat, ok: Bool, b: Maybe<&2, Bool>, mw: Maybe<&2, Word(p)>, -mv: Maybe<&2, Word(p)>, l: Le(Word(p), mw, mv)) ->
  Le(Word(1n+p), Pg.Program.unword.con(p, ok, b, mw), Pg.Program.unword.con(p, ok, b, mv)):
  match ok:
    case True{}:
      match b:
        case Some{+x}:
          match mw:
            case Some{+w}:
              %Equal.sym(Maybe<&2, Word(p)>, mv, Some{w}, l) : Le(Word(1n+p), Some{WCon{x, w}}, Pg.Program.unword.con(p, True{}, Some{x}, _))
              {==}
            case None{}:
              Unit{}
        case None{}:
          Unit{}
    case False{}:
      Unit{}

def unword.mono(n: Nat, t: Bk.Term) -> Le(Word(n), Pg.Program.unword(n, t), Pg.Program.unword(n, Term.whole(t))):
  match n:
    case 0n:
      match t:
        case Bk.Term.Var{_}:
          Unit{}
        case Bk.Term.Ref{_}:
          Unit{}
        case Bk.Term.Ann{_, _}:
          Unit{}
        case Bk.Term.Let{_, _, _}:
          Unit{}
        case Bk.Term.Typ{_}:
          Unit{}
        case Bk.Term.Min{_, _}:
          Unit{}
        case Bk.Term.All{_, _, _}:
          Unit{}
        case Bk.Term.Lam{_, _}:
          Unit{}
        case Bk.Term.App{_, _, _}:
          Unit{}
        case Bk.Term.Sig{_, _, _}:
          Unit{}
        case Bk.Term.Tup{q, a, b}:
          match q:
            case Bk.Quan.Q1{}:
              match a:
                case Bk.Term.Var{_}:
                  Unit{}
                case Bk.Term.Ref{_}:
                  Unit{}
                case Bk.Term.Ann{_, _}:
                  Unit{}
                case Bk.Term.Let{_, _, _}:
                  Unit{}
                case Bk.Term.Typ{_}:
                  Unit{}
                case Bk.Term.Min{_, _}:
                  Unit{}
                case Bk.Term.All{_, _, _}:
                  Unit{}
                case Bk.Term.Lam{_, _}:
                  Unit{}
                case Bk.Term.App{_, _, _}:
                  Unit{}
                case Bk.Term.Sig{_, _, _}:
                  Unit{}
                case Bk.Term.Tup{_, _, _}:
                  Unit{}
                case Bk.Term.Prj{_}:
                  Unit{}
                case Bk.Term.Enu{_}:
                  Unit{}
                case Bk.Term.Mat{_, _, _}:
                  Unit{}
                case Bk.Term.Efq{}:
                  Unit{}
                case Bk.Term.Eql{_, _, _}:
                  Unit{}
                case Bk.Term.Rfl{}:
                  Unit{}
                case Bk.Term.Rwt{_, _, _}:
                  Unit{}
                case Bk.Term.Lab{+k}:
                  match b:
                    case Bk.Term.Var{_}:
                      Unit{}
                    case Bk.Term.Ref{_}:
                      Unit{}
                    case Bk.Term.Ann{_, _}:
                      Unit{}
                    case Bk.Term.Let{_, _, _}:
                      Unit{}
                    case Bk.Term.Typ{_}:
                      Unit{}
                    case Bk.Term.Min{_, _}:
                      Unit{}
                    case Bk.Term.All{_, _, _}:
                      Unit{}
                    case Bk.Term.Lam{_, _}:
                      Unit{}
                    case Bk.Term.App{_, _, _}:
                      Unit{}
                    case Bk.Term.Sig{_, _, _}:
                      Unit{}
                    case Bk.Term.Tup{_, _, _}:
                      Unit{}
                    case Bk.Term.Prj{_}:
                      Unit{}
                    case Bk.Term.Enu{_}:
                      Unit{}
                    case Bk.Term.Mat{_, _, _}:
                      Unit{}
                    case Bk.Term.Efq{}:
                      Unit{}
                    case Bk.Term.Eql{_, _, _}:
                      Unit{}
                    case Bk.Term.Rfl{}:
                      Unit{}
                    case Bk.Term.Rwt{_, _, _}:
                      Unit{}
                    case Bk.Term.Lab{+u}:
                      le.refl(Word(0n), Pg.Program.unword.nil(Sd.Name.is_eq(k, Pg.Program.name.wnil()) && Sd.Name.is_eq(u, Pg.Program.name.unit())))
            case Bk.Quan.Q0{}:
              Unit{}
            case Bk.Quan.Q2{}:
              Unit{}
        case Bk.Term.Prj{_}:
          Unit{}
        case Bk.Term.Enu{_}:
          Unit{}
        case Bk.Term.Mat{_, _, _}:
          Unit{}
        case Bk.Term.Efq{}:
          Unit{}
        case Bk.Term.Eql{_, _, _}:
          Unit{}
        case Bk.Term.Rfl{}:
          Unit{}
        case Bk.Term.Rwt{_, _, _}:
          Unit{}
        case Bk.Term.Lab{_}:
          Unit{}
    case 1n++p:
      match t:
        case Bk.Term.Var{_}:
          Unit{}
        case Bk.Term.Ref{_}:
          Unit{}
        case Bk.Term.Ann{_, _}:
          Unit{}
        case Bk.Term.Let{_, _, _}:
          Unit{}
        case Bk.Term.Typ{_}:
          Unit{}
        case Bk.Term.Min{_, _}:
          Unit{}
        case Bk.Term.All{_, _, _}:
          Unit{}
        case Bk.Term.Lam{_, _}:
          Unit{}
        case Bk.Term.App{_, _, _}:
          Unit{}
        case Bk.Term.Sig{_, _, _}:
          Unit{}
        case Bk.Term.Tup{q, a, b}:
          match q:
            case Bk.Quan.Q1{}:
              match a:
                case Bk.Term.Var{_}:
                  Unit{}
                case Bk.Term.Ref{_}:
                  Unit{}
                case Bk.Term.Ann{_, _}:
                  Unit{}
                case Bk.Term.Let{_, _, _}:
                  Unit{}
                case Bk.Term.Typ{_}:
                  Unit{}
                case Bk.Term.Min{_, _}:
                  Unit{}
                case Bk.Term.All{_, _, _}:
                  Unit{}
                case Bk.Term.Lam{_, _}:
                  Unit{}
                case Bk.Term.App{_, _, _}:
                  Unit{}
                case Bk.Term.Sig{_, _, _}:
                  Unit{}
                case Bk.Term.Tup{_, _, _}:
                  Unit{}
                case Bk.Term.Prj{_}:
                  Unit{}
                case Bk.Term.Enu{_}:
                  Unit{}
                case Bk.Term.Mat{_, _, _}:
                  Unit{}
                case Bk.Term.Efq{}:
                  Unit{}
                case Bk.Term.Eql{_, _, _}:
                  Unit{}
                case Bk.Term.Rfl{}:
                  Unit{}
                case Bk.Term.Rwt{_, _, _}:
                  Unit{}
                case Bk.Term.Lab{+k}:
                  match b:
                    case Bk.Term.Var{_}:
                      Unit{}
                    case Bk.Term.Ref{_}:
                      Unit{}
                    case Bk.Term.Ann{_, _}:
                      Unit{}
                    case Bk.Term.Let{_, _, _}:
                      Unit{}
                    case Bk.Term.Typ{_}:
                      Unit{}
                    case Bk.Term.Min{_, _}:
                      Unit{}
                    case Bk.Term.All{_, _, _}:
                      Unit{}
                    case Bk.Term.Lam{_, _}:
                      Unit{}
                    case Bk.Term.App{_, _, _}:
                      Unit{}
                    case Bk.Term.Sig{_, _, _}:
                      Unit{}
                    case Bk.Term.Tup{q2, x, y}:
                      match q2:
                        case Bk.Quan.Q1{}:
                          match x:
                            case Bk.Term.Var{_}:
                              Unit{}
                            case Bk.Term.Ref{_}:
                              Unit{}
                            case Bk.Term.Ann{_, _}:
                              Unit{}
                            case Bk.Term.Let{_, _, _}:
                              Unit{}
                            case Bk.Term.Typ{_}:
                              Unit{}
                            case Bk.Term.Min{_, _}:
                              Unit{}
                            case Bk.Term.All{_, _, _}:
                              Unit{}
                            case Bk.Term.Lam{_, _}:
                              Unit{}
                            case Bk.Term.App{_, _, _}:
                              Unit{}
                            case Bk.Term.Sig{_, _, _}:
                              Unit{}
                            case Bk.Term.Tup{q3, xb, xu}:
                              match q3:
                                case Bk.Quan.Q1{}:
                                  match xb:
                                    case Bk.Term.Var{_}:
                                      Unit{}
                                    case Bk.Term.Ref{_}:
                                      Unit{}
                                    case Bk.Term.Ann{_, _}:
                                      Unit{}
                                    case Bk.Term.Let{_, _, _}:
                                      Unit{}
                                    case Bk.Term.Typ{_}:
                                      Unit{}
                                    case Bk.Term.Min{_, _}:
                                      Unit{}
                                    case Bk.Term.All{_, _, _}:
                                      Unit{}
                                    case Bk.Term.Lam{_, _}:
                                      Unit{}
                                    case Bk.Term.App{_, _, _}:
                                      Unit{}
                                    case Bk.Term.Sig{_, _, _}:
                                      Unit{}
                                    case Bk.Term.Tup{_, _, _}:
                                      Unit{}
                                    case Bk.Term.Prj{_}:
                                      Unit{}
                                    case Bk.Term.Enu{_}:
                                      Unit{}
                                    case Bk.Term.Mat{_, _, _}:
                                      Unit{}
                                    case Bk.Term.Efq{}:
                                      Unit{}
                                    case Bk.Term.Eql{_, _, _}:
                                      Unit{}
                                    case Bk.Term.Rfl{}:
                                      Unit{}
                                    case Bk.Term.Rwt{_, _, _}:
                                      Unit{}
                                    case Bk.Term.Lab{+bb}:
                                      match xu:
                                        case Bk.Term.Var{_}:
                                          Unit{}
                                        case Bk.Term.Ref{_}:
                                          Unit{}
                                        case Bk.Term.Ann{_, _}:
                                          Unit{}
                                        case Bk.Term.Let{_, _, _}:
                                          Unit{}
                                        case Bk.Term.Typ{_}:
                                          Unit{}
                                        case Bk.Term.Min{_, _}:
                                          Unit{}
                                        case Bk.Term.All{_, _, _}:
                                          Unit{}
                                        case Bk.Term.Lam{_, _}:
                                          Unit{}
                                        case Bk.Term.App{_, _, _}:
                                          Unit{}
                                        case Bk.Term.Sig{_, _, _}:
                                          Unit{}
                                        case Bk.Term.Tup{_, _, _}:
                                          Unit{}
                                        case Bk.Term.Prj{_}:
                                          Unit{}
                                        case Bk.Term.Enu{_}:
                                          Unit{}
                                        case Bk.Term.Mat{_, _, _}:
                                          Unit{}
                                        case Bk.Term.Efq{}:
                                          Unit{}
                                        case Bk.Term.Eql{_, _, _}:
                                          Unit{}
                                        case Bk.Term.Rfl{}:
                                          Unit{}
                                        case Bk.Term.Rwt{_, _, _}:
                                          Unit{}
                                        case Bk.Term.Lab{+u1}:
                                          match y:
                                            case Bk.Term.Var{_}:
                                              Unit{}
                                            case Bk.Term.Ref{_}:
                                              Unit{}
                                            case Bk.Term.Ann{_, _}:
                                              Unit{}
                                            case Bk.Term.Let{_, _, _}:
                                              Unit{}
                                            case Bk.Term.Typ{_}:
                                              Unit{}
                                            case Bk.Term.Min{_, _}:
                                              Unit{}
                                            case Bk.Term.All{_, _, _}:
                                              Unit{}
                                            case Bk.Term.Lam{_, _}:
                                              Unit{}
                                            case Bk.Term.App{_, _, _}:
                                              Unit{}
                                            case Bk.Term.Sig{_, _, _}:
                                              Unit{}
                                            case Bk.Term.Tup{q4, +w, z}:
                                              match q4:
                                                case Bk.Quan.Q1{}:
                                                  match z:
                                                    case Bk.Term.Var{_}:
                                                      Unit{}
                                                    case Bk.Term.Ref{_}:
                                                      Unit{}
                                                    case Bk.Term.Ann{_, _}:
                                                      Unit{}
                                                    case Bk.Term.Let{_, _, _}:
                                                      Unit{}
                                                    case Bk.Term.Typ{_}:
                                                      Unit{}
                                                    case Bk.Term.Min{_, _}:
                                                      Unit{}
                                                    case Bk.Term.All{_, _, _}:
                                                      Unit{}
                                                    case Bk.Term.Lam{_, _}:
                                                      Unit{}
                                                    case Bk.Term.App{_, _, _}:
                                                      Unit{}
                                                    case Bk.Term.Sig{_, _, _}:
                                                      Unit{}
                                                    case Bk.Term.Tup{_, _, _}:
                                                      Unit{}
                                                    case Bk.Term.Prj{_}:
                                                      Unit{}
                                                    case Bk.Term.Enu{_}:
                                                      Unit{}
                                                    case Bk.Term.Mat{_, _, _}:
                                                      Unit{}
                                                    case Bk.Term.Efq{}:
                                                      Unit{}
                                                    case Bk.Term.Eql{_, _, _}:
                                                      Unit{}
                                                    case Bk.Term.Rfl{}:
                                                      Unit{}
                                                    case Bk.Term.Rwt{_, _, _}:
                                                      Unit{}
                                                    case Bk.Term.Lab{+u2}:
                                                      unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
                                                        Pg.Program.unbit(bb), Pg.Program.unword(p, w), Pg.Program.unword(p, Term.whole(w)), unword.mono(p, w))
                                                case Bk.Quan.Q0{}:
                                                  Unit{}
                                                case Bk.Quan.Q2{}:
                                                  Unit{}
                                            case Bk.Term.Prj{_}:
                                              Unit{}
                                            case Bk.Term.Enu{_}:
                                              Unit{}
                                            case Bk.Term.Mat{_, _, _}:
                                              Unit{}
                                            case Bk.Term.Efq{}:
                                              Unit{}
                                            case Bk.Term.Eql{_, _, _}:
                                              Unit{}
                                            case Bk.Term.Rfl{}:
                                              Unit{}
                                            case Bk.Term.Rwt{_, _, _}:
                                              Unit{}
                                            case Bk.Term.Lab{_}:
                                              Unit{}
                                case Bk.Quan.Q0{}:
                                  Unit{}
                                case Bk.Quan.Q2{}:
                                  Unit{}
                            case Bk.Term.Prj{_}:
                              Unit{}
                            case Bk.Term.Enu{_}:
                              Unit{}
                            case Bk.Term.Mat{_, _, _}:
                              Unit{}
                            case Bk.Term.Efq{}:
                              Unit{}
                            case Bk.Term.Eql{_, _, _}:
                              Unit{}
                            case Bk.Term.Rfl{}:
                              Unit{}
                            case Bk.Term.Rwt{_, _, _}:
                              Unit{}
                            case Bk.Term.Lab{_}:
                              Unit{}
                        case Bk.Quan.Q0{}:
                          Unit{}
                        case Bk.Quan.Q2{}:
                          Unit{}
                    case Bk.Term.Prj{_}:
                      Unit{}
                    case Bk.Term.Enu{_}:
                      Unit{}
                    case Bk.Term.Mat{_, _, _}:
                      Unit{}
                    case Bk.Term.Efq{}:
                      Unit{}
                    case Bk.Term.Eql{_, _, _}:
                      Unit{}
                    case Bk.Term.Rfl{}:
                      Unit{}
                    case Bk.Term.Rwt{_, _, _}:
                      Unit{}
                    case Bk.Term.Lab{_}:
                      Unit{}
            case Bk.Quan.Q0{}:
              Unit{}
            case Bk.Quan.Q2{}:
              Unit{}
        case Bk.Term.Prj{_}:
          Unit{}
        case Bk.Term.Enu{_}:
          Unit{}
        case Bk.Term.Mat{_, _, _}:
          Unit{}
        case Bk.Term.Efq{}:
          Unit{}
        case Bk.Term.Eql{_, _, _}:
          Unit{}
        case Bk.Term.Rfl{}:
          Unit{}
        case Bk.Term.Rwt{_, _, _}:
          Unit{}
        case Bk.Term.Lab{_}:
          Unit{}

def unbytes.con(ok: Bool, mw: Maybe<&2, Word(8n)>, -mw2: Maybe<&2, Word(8n)>, mb: Maybe<&2, List<&2, Word(8n)>>, -mb2: Maybe<&2, List<&2, Word(8n)>>,
  g: Le(Word(8n), mw, mw2), k: Le(List<&2, Word(8n)>, mb, mb2)) -> Le(List<&2, Word(8n)>, Pg.Program.unbytes.con(ok, mw, mb), Pg.Program.unbytes.con(ok, mw2, mb2)):
  match ok:
    case True{}:
      match mw:
        case Some{+x}:
          match mb:
            case Some{+y}:
              %Equal.sym(Maybe<&2, Word(8n)>, mw2, Some{x}, g) : Le(List<&2, Word(8n)>, Some{Con{x, y}}, Pg.Program.unbytes.con(True{}, _, mb2))
              %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, mb2, Some{y}, k) : Le(List<&2, Word(8n)>, Some{Con{x, y}}, Pg.Program.unbytes.con(True{}, Some{x}, _))
              {==}
            case None{}:
              Unit{}
        case None{}:
          Unit{}
    case False{}:
      Unit{}

def unbytes.mono(t: Bk.Term) -> Le(List<&2, Word(8n)>, Pg.Program.unbytes(t), Pg.Program.unbytes(Term.whole(t))):
  match t:
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{_, _}:
      Unit{}
    case Bk.Term.Let{_, _, _}:
      Unit{}
    case Bk.Term.Typ{_}:
      Unit{}
    case Bk.Term.Min{_, _}:
      Unit{}
    case Bk.Term.All{_, _, _}:
      Unit{}
    case Bk.Term.Lam{_, _}:
      Unit{}
    case Bk.Term.App{_, _, _}:
      Unit{}
    case Bk.Term.Sig{_, _, _}:
      Unit{}
    case Bk.Term.Tup{q, a, b}:
      match q:
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Var{_}:
              Unit{}
            case Bk.Term.Ref{_}:
              Unit{}
            case Bk.Term.Ann{_, _}:
              Unit{}
            case Bk.Term.Let{_, _, _}:
              Unit{}
            case Bk.Term.Typ{_}:
              Unit{}
            case Bk.Term.Min{_, _}:
              Unit{}
            case Bk.Term.All{_, _, _}:
              Unit{}
            case Bk.Term.Lam{_, _}:
              Unit{}
            case Bk.Term.App{_, _, _}:
              Unit{}
            case Bk.Term.Sig{_, _, _}:
              Unit{}
            case Bk.Term.Tup{_, _, _}:
              Unit{}
            case Bk.Term.Prj{_}:
              Unit{}
            case Bk.Term.Enu{_}:
              Unit{}
            case Bk.Term.Mat{_, _, _}:
              Unit{}
            case Bk.Term.Efq{}:
              Unit{}
            case Bk.Term.Eql{_, _, _}:
              Unit{}
            case Bk.Term.Rfl{}:
              Unit{}
            case Bk.Term.Rwt{_, _, _}:
              Unit{}
            case Bk.Term.Lab{+k}:
              match b:
                case Bk.Term.Var{_}:
                  Unit{}
                case Bk.Term.Ref{_}:
                  Unit{}
                case Bk.Term.Ann{_, _}:
                  Unit{}
                case Bk.Term.Let{_, _, _}:
                  Unit{}
                case Bk.Term.Typ{_}:
                  Unit{}
                case Bk.Term.Min{_, _}:
                  Unit{}
                case Bk.Term.All{_, _, _}:
                  Unit{}
                case Bk.Term.Lam{_, _}:
                  Unit{}
                case Bk.Term.App{_, _, _}:
                  Unit{}
                case Bk.Term.Sig{_, _, _}:
                  Unit{}
                case Bk.Term.Tup{q2, +w, r}:
                  match q2:
                    case Bk.Quan.Q1{}:
                      match r:
                        case Bk.Term.Var{_}:
                          Unit{}
                        case Bk.Term.Ref{_}:
                          Unit{}
                        case Bk.Term.Ann{_, _}:
                          Unit{}
                        case Bk.Term.Let{_, _, _}:
                          Unit{}
                        case Bk.Term.Typ{_}:
                          Unit{}
                        case Bk.Term.Min{_, _}:
                          Unit{}
                        case Bk.Term.All{_, _, _}:
                          Unit{}
                        case Bk.Term.Lam{_, _}:
                          Unit{}
                        case Bk.Term.App{_, _, _}:
                          Unit{}
                        case Bk.Term.Sig{_, _, _}:
                          Unit{}
                        case Bk.Term.Tup{q3, +rest, l}:
                          match q3:
                            case Bk.Quan.Q1{}:
                              match l:
                                case Bk.Term.Var{_}:
                                  Unit{}
                                case Bk.Term.Ref{_}:
                                  Unit{}
                                case Bk.Term.Ann{_, _}:
                                  Unit{}
                                case Bk.Term.Let{_, _, _}:
                                  Unit{}
                                case Bk.Term.Typ{_}:
                                  Unit{}
                                case Bk.Term.Min{_, _}:
                                  Unit{}
                                case Bk.Term.All{_, _, _}:
                                  Unit{}
                                case Bk.Term.Lam{_, _}:
                                  Unit{}
                                case Bk.Term.App{_, _, _}:
                                  Unit{}
                                case Bk.Term.Sig{_, _, _}:
                                  Unit{}
                                case Bk.Term.Tup{_, _, _}:
                                  Unit{}
                                case Bk.Term.Prj{_}:
                                  Unit{}
                                case Bk.Term.Enu{_}:
                                  Unit{}
                                case Bk.Term.Mat{_, _, _}:
                                  Unit{}
                                case Bk.Term.Efq{}:
                                  Unit{}
                                case Bk.Term.Eql{_, _, _}:
                                  Unit{}
                                case Bk.Term.Rfl{}:
                                  Unit{}
                                case Bk.Term.Rwt{_, _, _}:
                                  Unit{}
                                case Bk.Term.Lab{+u}:
                                  unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, w), Pg.Program.unword(8n, Term.whole(w)),
                                    Pg.Program.unbytes(rest), Pg.Program.unbytes(Term.whole(rest)), unword.mono(8n, w), unbytes.mono(rest))
                            case Bk.Quan.Q0{}:
                              Unit{}
                            case Bk.Quan.Q2{}:
                              Unit{}
                        case Bk.Term.Prj{_}:
                          Unit{}
                        case Bk.Term.Enu{_}:
                          Unit{}
                        case Bk.Term.Mat{_, _, _}:
                          Unit{}
                        case Bk.Term.Efq{}:
                          Unit{}
                        case Bk.Term.Eql{_, _, _}:
                          Unit{}
                        case Bk.Term.Rfl{}:
                          Unit{}
                        case Bk.Term.Rwt{_, _, _}:
                          Unit{}
                        case Bk.Term.Lab{_}:
                          Unit{}
                    case Bk.Quan.Q0{}:
                      Unit{}
                    case Bk.Quan.Q2{}:
                      Unit{}
                case Bk.Term.Prj{_}:
                  Unit{}
                case Bk.Term.Enu{_}:
                  Unit{}
                case Bk.Term.Mat{_, _, _}:
                  Unit{}
                case Bk.Term.Efq{}:
                  Unit{}
                case Bk.Term.Eql{_, _, _}:
                  Unit{}
                case Bk.Term.Rfl{}:
                  Unit{}
                case Bk.Term.Rwt{_, _, _}:
                  Unit{}
                case Bk.Term.Lab{+u}:
                  le.refl(List<&2, Word(8n)>, Pg.Program.unbytes.nil(Sd.Name.is_eq(k, Pg.Program.name.nil()) && Sd.Name.is_eq(u, Pg.Program.name.unit())))
        case Bk.Quan.Q0{}:
          Unit{}
        case Bk.Quan.Q2{}:
          Unit{}
    case Bk.Term.Prj{_}:
      Unit{}
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Mat{_, _, _}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, _}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{_, _, _}:
      Unit{}
    case Bk.Term.Lab{_}:
      Unit{}

# O3a: a list of bytes is whole already, so the whole of a value that is bytes is the same
# bytes; for every program
def bytes.whole(+v: Cd.Val, +o: List<&2, Word(8n)>, h: {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Sp.Val.bytes(Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  %term.of(v) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  le.some(List<&2, Word(8n)>, Pg.Program.unbytes(Sp.Term.of(v)), Pg.Program.unbytes(Term.whole(Sp.Term.of(v))), o, h, unbytes.mono(Sp.Term.of(v)))


# Starts
# ------

def ref.out(+k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>) -> {Nv.Out.code(Nv.Ref.out(k, g)) == Cd.Code.whole(Nv.Out.code(Nv.Ref.out(k, g))) : Cd.Code}:
  match g:
    case Some{x}:
      match x:
        case Nv.Sig.fun{_}:
          {==}
        case Nv.Sig.run{}:
          {==}
    case None{}:
      {==}

def start(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>) -> {Nv.Book.start(sg, k) == Cd.Code.whole(Nv.Book.start(sg, k)) : Cd.Code}:
  %ref.out(k, Nm.Trie.get(Nv.Sig, k, sg)) : {Nv.Book.start(sg, k) == Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], _}} : Cd.Code}
  {==}

def of.bit(b: Bool) -> {Sp.Val.of(Pg.Program.bit(b)) == Val.all(Sp.Val.of(Pg.Program.bit(b))) : Cd.Val}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def of.word(n: Nat, w: Word(n)) -> {Sp.Val.of(Pg.Program.word(n, w)) == Val.all(Sp.Val.of(Pg.Program.word(n, w))) : Cd.Val}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          +l = {Cd.Val.lab{Pg.Program.name.wcon()} : Cd.Val}
          +u = {Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}
          +r = {Sp.Val.of(Pg.Program.word(1n+p, WCon{b, t})) : Cd.Val}
          %of.bit(b) : {r == Cd.Val.tup{Bk.Quan.Q1{}, l, Cd.Val.tup{Bk.Quan.Q1{}, _, Cd.Val.tup{Bk.Quan.Q1{}, Val.all(Sp.Val.of(Pg.Program.word(p, t))), u}}} : Cd.Val}
          %of.word(p, t) : {r == Cd.Val.tup{Bk.Quan.Q1{}, l, Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(Pg.Program.bit(b)), Cd.Val.tup{Bk.Quan.Q1{}, _, u}}} : Cd.Val}
          {==}

def of.bytes(i: List<&2, Word(8n)>) -> {Sp.Val.of(Pg.Program.bytes(i)) == Val.all(Sp.Val.of(Pg.Program.bytes(i))) : Cd.Val}:
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +l = {Cd.Val.lab{Pg.Program.name.con()} : Cd.Val}
      +u = {Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}
      +r = {Sp.Val.of(Pg.Program.bytes(Con{b, rest})) : Cd.Val}
      %of.word(8n, b) : {r == Cd.Val.tup{Bk.Quan.Q1{}, l, Cd.Val.tup{Bk.Quan.Q1{}, _, Cd.Val.tup{Bk.Quan.Q1{}, Val.all(Sp.Val.of(Pg.Program.bytes(rest))), u}}} : Cd.Val}
      %of.bytes(rest) : {r == Cd.Val.tup{Bk.Quan.Q1{}, l, Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(Pg.Program.word(8n, b)), Cd.Val.tup{Bk.Quan.Q1{}, _, u}}} : Cd.Val}
      {==}

# O4a: the start of a book holds no pair of the quantity Q2
def begin.whole(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {Step.whole(Sp.Book.begin(ds, i)) == Sp.Book.begin(ds, i) : Cd.Step}:
  +sg = Nv.Sigs.of(ds)
  +v = {Sp.Val.of(Pg.Program.bytes(i)) : Cd.Val}
  %start(sg, Pg.Program.name.main()) : {Cd.Step.next{Cd.State{_, Cd.Val.con{Val.all(v), Cd.Val.nil{}}, Nil{}}} == Sp.Book.begin(ds, i) : Cd.Step}
  %of.bytes(i) : {Cd.Step.next{Cd.State{Nv.Book.start(sg, Pg.Program.name.main()), Cd.Val.con{_, Cd.Val.nil{}}, Nil{}}} == Sp.Book.begin(ds, i) : Cd.Step}
  {==}
