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
import ../../../Shared/proofs/split.bend as By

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
      fs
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
      ds
    case Con{d, rest}:
      Con{Cd.Def.whole(d), Defs.whole(rest)}

# Tools
# -----

def Mb.all(m: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match m:
    case Some{x}:
      Some{Val.all(x)}
    case None{}:
      m

def Df.whole(m: Maybe<&2, Cd.Def>) -> Maybe<&2, Cd.Def>:
  match m:
    case Some{d}:
      Some{Cd.Def.whole(d)}
    case None{}:
      m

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
    case Cd.Val.con{_, +b}:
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

def find(ds: List<&2, Cd.Def>, +k: List<&2, Word(8n)>) -> {Df.whole(Cd.Def.find(ds, k)) == Cd.Def.find(Defs.whole(ds), k) : Maybe<&2, Cd.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %{\{Cd.Def.fun: _ => _ => _ => {==}; \{Cd.Def.run: _ => _ => {==}; \{}}} : @d2: Cd.Def -> {Cd.Def.name(d2) == Cd.Def.name(Cd.Def.whole(d2)) : List<&2, Word(8n)>}}(d) : {Df.whole(Cd.Def.find.if(Sd.Name.is_eq(Cd.Def.name(d), k), d, u => Cd.Def.find(rest, k))) == Cd.Def.find.if(Sd.Name.is_eq(_, k), Cd.Def.whole(d), u => Cd.Def.find(Defs.whole(rest), k)) : Maybe<&2, Cd.Def>}
      By.bool(Sd.Name.is_eq(Cd.Def.name(d), k), hit => {Df.whole(Cd.Def.find.if(hit, d, u => Cd.Def.find(rest, k))) == Cd.Def.find.if(hit, Cd.Def.whole(d), u => Cd.Def.find(Defs.whole(rest), k)) : Maybe<&2, Cd.Def>}, {==}, find(rest, k))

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
      {\{Some: \{Cd.Def.fun: _ => _ => _ => {==}; \{Cd.Def.run: _ => _ => {==}; \{}}}; \{None: {==}; \{}}} : @m2: Maybe<&2, Cd.Def> -> {Mb.all(Cd.Val.glo(m2)) == Cd.Val.glo(Df.whole(m2)) : Maybe<&2, Cd.Val>}}(Cd.Def.find(ds, k))
    case Cd.Atom.bad{}:
      {==}

def vals(+ds: List<&2, Cd.Def>, +e: Cd.Val, as: List<&2, Cd.Atom>) -> {Mb.all(Cd.Atom.vals(ds, e, as)) == Cd.Atom.vals(Defs.whole(ds), Val.all(e), as) : Maybe<&2, Cd.Val>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %atom(ds, e, a) : {Mb.all(Cd.Atom.vals.con(Cd.Atom.val(ds, e, a), Cd.Atom.vals(ds, e, rest))) == Cd.Atom.vals.con(_, Cd.Atom.vals(Defs.whole(ds), Val.all(e), rest)) : Maybe<&2, Cd.Val>}
      %vals(ds, e, rest) : {Mb.all(Cd.Atom.vals.con(Cd.Atom.val(ds, e, a), Cd.Atom.vals(ds, e, rest))) == Cd.Atom.vals.con(Mb.all(Cd.Atom.val(ds, e, a)), _) : Maybe<&2, Cd.Val>}
      {\{Some: _ => \{Some: _ => {==}; \{None: {==}; \{}}}; \{None: \{Some: _ => {==}; \{None: {==}; \{}}}; \{}}} : @x2: Maybe<&2, Cd.Val> -> @y2: Maybe<&2, Cd.Val> -> {Mb.all(Cd.Atom.vals.con(x2, y2)) == Cd.Atom.vals.con(Mb.all(x2), Mb.all(y2)) : Maybe<&2, Cd.Val>}}(Cd.Atom.val(ds, e, a), Cd.Atom.vals(ds, e, rest))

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
      %dead(q) : {Cd.Val.is_data(v) == Bool.and(Bool.or(_, Cd.Val.is_data(Val.all(a))), Cd.Val.is_data(Val.all(b))) : Bool}
      %is_data(a) : {Cd.Val.is_data(v) == Bool.and(Bool.or(Cd.Quan.is_dead(q), _), Cd.Val.is_data(Val.all(b))) : Bool}
      %is_data(b) : {Cd.Val.is_data(v) == Bool.and(Bool.or(Cd.Quan.is_dead(q), Cd.Val.is_data(a)), _) : Bool}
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

def fields(n: Nat, +v: Cd.Val) -> {Mb.all(Cd.Val.fields(n, v)) == Cd.Val.fields(n, Val.all(v)) : Maybe<&2, Cd.Val>}:
  match n:
    case 0n:
      %{\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @v2: Cd.Val -> {Cd.Val.is_unit(v2) == Cd.Val.is_unit(Val.all(v2)) : Bool}}(v) : {Mb.all(Cd.Val.fields.end(Cd.Val.is_unit(v))) == Cd.Val.fields.end(_) : Maybe<&2, Cd.Val>}
      By.bool(Cd.Val.is_unit(v), ok => {Mb.all(Cd.Val.fields.end(ok)) == Cd.Val.fields.end(ok) : Maybe<&2, Cd.Val>}, {==}, {==})
    case 1n++p:
      match v:
        case Cd.Val.tup{+q, +a, +b}:
          %dead(q) : {Mb.all(Cd.Val.fields.con(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b))) == Cd.Val.fields.con(_, Val.all(a), Cd.Val.fields(p, Val.all(b))) : Maybe<&2, Cd.Val>}
          %fields(p, b) : {Mb.all(Cd.Val.fields.con(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b))) == Cd.Val.fields.con(Cd.Quan.is_dead(q), Val.all(a), _) : Maybe<&2, Cd.Val>}
          {\{False: \{Some: _ => {==}; \{None: {==}; \{}}}; \{True: \{Some: _ => {==}; \{None: {==}; \{}}}; \{}}} : @dd2: Bool -> @r2: Maybe<&2, Cd.Val> -> {Mb.all(Cd.Val.fields.con(dd2, a, r2)) == Cd.Val.fields.con(dd2, Val.all(a), Mb.all(r2)) : Maybe<&2, Cd.Val>}}(Cd.Quan.is_dead(q), Cd.Val.fields(p, b))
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

def eval(v: Cd.Val, +fs: List<&2, Cd.Frame>) -> {Cd.Step.eval(Val.all(v), Frames.whole(fs)) == Step.whole(Cd.Step.eval(v, fs)) : Cd.Step}:
  match v:
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.tup{+q, +a, +b}:
      %dead(q) : {Cd.Step.eval.tup(_, Cd.Quan.whole(q), Val.all(a), Val.all(b), Frames.whole(fs)) == Step.whole(Cd.Step.eval(v, fs)) : Cd.Step}
      By.bool(Cd.Quan.is_dead(q), dd => {Cd.Step.eval.tup(dd, Cd.Quan.whole(q), Val.all(a), Val.all(b), Frames.whole(fs)) == Step.whole(Cd.Step.eval.tup(dd, q, a, b, fs)) : Cd.Step}, {==}, {==})
    case Cd.Val.lab{+k}:
      ret(v, fs)
    case Cd.Val.rfl{}:
      ret(v, fs)
    case Cd.Val.opq{}:
      ret(v, fs)
    case Cd.Val.nil{}:
      ret(v, fs)
    case Cd.Val.fun{+d, +f, +vs}:
      ret(v, fs)
    case Cd.Val.pap{+k, +d, +vs}:
      ret(v, fs)
    case Cd.Val.con{+a, +b}:
      ret(v, fs)

def pass(ok: Bool, -s: Cd.State) -> {Cd.Step.if(ok, State.whole(s)) == Step.whole(Cd.Step.if(ok, s)) : Cd.Step}:
  match ok:
    case True{}:
      {==}
    case False{}:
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

def app(+ds: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.app(Defs.whole(ds), d, Val.all(f), Val.all(x), Frames.whole(fs)) == Step.whole(Cd.Step.app(ds, d, f, x, fs)) : Cd.Step}:
  match f:
    case Cd.Val.fun{+d2, +g, +vs}:
      %snoc(vs, x) : {Cd.Step.if(Cd.Bool.is_eq(d, d2), Cd.State{Cd.Code.whole(g), _, Frames.whole(fs)}) == Step.whole(Cd.Step.if(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs})) : Cd.Step}
      pass(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs})
    case Cd.Val.pap{+k, +d2, +vs}:
      By.bool(Cd.Bool.is_eq(d, d2), ok => {Cd.Step.app.pap(ok, Defs.whole(ds), k, Val.all(vs), d, Val.all(x), Frames.whole(fs)) == Step.whole(Cd.Step.app.pap(ok, ds, k, vs, d, x, fs)) : Cd.Step}, (+y = {Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}} : Cd.Val}; %find(ds, k) : {Cd.Step.call(_, Cd.Val.append(Val.all(vs), Val.all(y)), Frames.whole(fs)) == Step.whole(Cd.Step.call(Cd.Def.find(ds, k), Cd.Val.append(vs, y), fs)) : Cd.Step}; %append(vs, y) : {Cd.Step.call(Df.whole(Cd.Def.find(ds, k)), _, Frames.whole(fs)) == Step.whole(Cd.Step.call(Cd.Def.find(ds, k), Cd.Val.append(vs, y), fs)) : Cd.Step}; call(Cd.Def.find(ds, k), Cd.Val.append(vs, y), fs)), {==})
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
              %{\{Cd.Val.con: _ => _ => {==}; \{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.nil: {==}; \{}}}}}}}}}} : @xs2: Cd.Val -> {Frames.whole(Cd.Step.apply.rest(t, xs2, fs)) == Cd.Step.apply.rest(t, Val.all(xs2), Frames.whole(fs)) : List<&2, Cd.Frame>}}(more) : {Cd.Step.apply.if(Defs.whole(ds), Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, Val.all(f), Val.all(x), _) ==
                Step.whole(Cd.Step.apply.if(ds, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, Cd.Step.apply.rest(t, more, fs))) : Cd.Step}
              {\{True: _ => app(ds, True{}, f, x, Cd.Step.apply.rest(t, more, fs)); \{False: \{False: app(ds, False{}, f, x, Cd.Step.apply.rest(t, more, fs)); \{True: {==}; \{}}}; \{}}} : @dead2: Bool -> @t2: Bool -> {Cd.Step.apply.if(Defs.whole(ds), dead2, t2, Val.all(f), Val.all(x), Frames.whole(Cd.Step.apply.rest(t, more, fs))) == Step.whole(Cd.Step.apply.if(ds, dead2, t2, f, x, Cd.Step.apply.rest(t, more, fs))) : Cd.Step}}(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t)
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

def case.lab(x: Cd.Val, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Cd.Code, +m: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  {Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, Val.all(x), Val.all(t)}, k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) ==
    Step.whole(Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, x, t}, k, n, h, m, e, fs)) : Cd.Step}:
  match x:
    case Cd.Val.lab{+j}:
      %fields(n, t) : {Cd.Step.case.if(Sd.Name.is_eq(j, k), _, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) ==
        Step.whole(Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, e, fs)) : Cd.Step}
      By.bool(Sd.Name.is_eq(j, k), hit => {Cd.Step.case.if(hit, Mb.all(Cd.Val.fields(n, t)), Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.case.if(hit, Cd.Val.fields(n, t), h, m, e, fs)) : Cd.Step}, By.maybe(Cd.Val, Cd.Val.fields(n, t), vs2 => {Cd.Step.case.hit(Mb.all(vs2), Cd.Code.whole(h), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.case.hit(vs2, h, e, fs)) : Cd.Step}, {==}, +xs => (%append(e, xs) : {Cd.Step.next{Cd.State{Cd.Code.whole(h), _, Frames.whole(fs)}} == Step.whole(Cd.Step.next{Cd.State{h, Cd.Val.append(e, xs), fs}}) : Cd.Step}; {==})), {==})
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

# O1: a step of the whole book from the whole state is the whole of the step. f: the state
# is fine (Ks.code.fine), so that a constant is Data, where Cd.Val.whole is Val.all
def step.whole(+ds: List<&2, Cd.Def>, +s: Cd.State, f: {Ks.State.is_fine(ds, s) == True{} : Bool}) ->
  {Cd.State.step(Defs.whole(ds), State.whole(s)) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}:
  match s:
    case Cd.State{c, +e, +fs}:
      match c:
        case Cd.Code.ret{+a}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.ret(v, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.ret(v, fs), v => Cd.Step.ret(v, Frames.whole(fs)), +v => ret(v, fs))
        case Cd.Code.lit{v}:
          match v:
            case Cd.Val.tup{_, _, _}:
              {==}
            case Cd.Val.lab{+k2}:
              ret(v, fs)
            case Cd.Val.rfl{}:
              ret(v, fs)
            case Cd.Val.opq{}:
              ret(v, fs)
            case Cd.Val.nil{}:
              ret(v, fs)
            case Cd.Val.fun{+d2, +f3, +vs2}:
              S.no({Cd.Step.lit(Cd.Val.whole(v), Frames.whole(fs)) == Step.whole(Cd.Step.lit(v, fs)) : Cd.Step}, f)
            case Cd.Val.exp{+f3, +vs2}:
              S.no({Cd.Step.lit(Cd.Val.whole(v), Frames.whole(fs)) == Step.whole(Cd.Step.lit(v, fs)) : Cd.Step}, f)
            case Cd.Val.pap{+k2, +d2, +vs2}:
              S.no({Cd.Step.lit(Cd.Val.whole(v), Frames.whole(fs)) == Step.whole(Cd.Step.lit(v, fs)) : Cd.Step}, f)
            case Cd.Val.con{+a2, +b2}:
              S.no({Cd.Step.lit(Cd.Val.whole(v), Frames.whole(fs)) == Step.whole(Cd.Step.lit(v, fs)) : Cd.Step}, f)
        case Cd.Code.eval{+a}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.eval(v, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.eval(v, fs), v => Cd.Step.eval(v, Frames.whole(fs)), +v => eval(v, fs))
        case Cd.Code.app{+d, +f2, +x}:
          %atom(ds, e, f2) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), x), g => y => Cd.Step.app(Defs.whole(ds), d, g, y, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.app{d, f2, x}, e, fs})) : Cd.Step}
          %atom(ds, e, x) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, f2)), _, g => y => Cd.Step.app(Defs.whole(ds), d, g, y, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, Cd.State{Cd.Code.app{d, f2, x}, e, fs})) : Cd.Step}
          with2(Cd.Atom.val(ds, e, f2), Cd.Atom.val(ds, e, x), g => y => Cd.Step.app(ds, d, g, y, fs), g => y => Cd.Step.app(Defs.whole(ds), d, g, y, Frames.whole(fs)), +g => +y => app(ds, d, g, y, fs))
        case Cd.Code.apply{+t, +f2, +p}:
          %atom(ds, e, f2) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), p), g => xs => Cd.Step.apply(Defs.whole(ds), t, g, xs, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          %atom(ds, e, p) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, f2)), _, g => xs => Cd.Step.apply(Defs.whole(ds), t, g, xs, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with2(Cd.Atom.val(ds, e, f2), Cd.Atom.val(ds, e, p), g => xs => Cd.Step.apply(ds, t, g, xs, fs), g => xs => Cd.Step.apply(Defs.whole(ds), t, g, xs, Frames.whole(fs)), +g => +xs => apply(ds, t, g, xs, fs))
        case Cd.Code.call{+k, +as}:
          %find(ds, k) : {Cd.Step.with(Cd.Atom.vals(Defs.whole(ds), Val.all(e), as), vs => Cd.Step.call(_, vs, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.call(Df.whole(Cd.Def.find(ds, k)), vs, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.call(Cd.Def.find(ds, k), vs, fs), vs => Cd.Step.call(Df.whole(Cd.Def.find(ds, k)), vs, Frames.whole(fs)), +vs => call(Cd.Def.find(ds, k), vs, fs))
        case Cd.Code.jump{+k}:
          %find(ds, k) : {Cd.Step.jump(_, Frames.whole(fs)) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          {\{Some: \{Cd.Def.run: _ => _ => {==}; \{Cd.Def.fun: _ => _ => _ => {==}; \{}}}; \{None: {==}; \{}}} : @d3: Maybe<&2, Cd.Def> -> {Cd.Step.jump(Df.whole(d3), Frames.whole(fs)) == Step.whole(Cd.Step.jump(d3, fs)) : Cd.Step}}(Cd.Def.find(ds, k))
        case Cd.Code.push{+f2, +as, +c2}:
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Val.all(e), Con{Cd.Frame{Cd.Code.whole(f2), vs}, Frames.whole(fs)}}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, e, Con{Cd.Frame{f2, vs}, fs}}}, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Val.all(e), Con{Cd.Frame{Cd.Code.whole(f2), vs}, Frames.whole(fs)}}}, +vs => {==})
        case Cd.Code.tup{+q, +a, +b, +c2}:
          %atom(ds, e, a) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), b), x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.tup{Cd.Quan.whole(q), x, y}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          %atom(ds, e, b) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, a)), _, x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.tup{Cd.Quan.whole(q), x, y}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with2(Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}}, x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.tup{Cd.Quan.whole(q), x, y}), Frames.whole(fs)}}, +x => +y => next.snoc(c2, e, Cd.Val.tup{q, x, y}, fs))
        case Cd.Code.con{+a, +b, +c2}:
          %atom(ds, e, a) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), b), x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.con{x, y}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          %atom(ds, e, b) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, a)), _, x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.con{x, y}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with2(Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}}, x => y => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.con{x, y}), Frames.whole(fs)}}, +x => +y => next.snoc(c2, e, Cd.Val.con{x, y}, fs))
        case Cd.Code.clo{+d, +f2, +as, +c2}:
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.fun{d, Cd.Code.whole(f2), vs}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f2, vs}), fs}}, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.fun{d, Cd.Code.whole(f2), vs}), Frames.whole(fs)}}, +vs => next.snoc(c2, e, Cd.Val.fun{d, f2, vs}, fs))
        case Cd.Code.exp{+f2, +as, +c2}:
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.exp{Cd.Code.whole(f2), vs}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f2, vs}), fs}}, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.exp{Cd.Code.whole(f2), vs}), Frames.whole(fs)}}, +vs => next.snoc(c2, e, Cd.Val.exp{f2, vs}, fs))
        case Cd.Code.pap{+k, +d, +a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, xs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.pap{k, d, xs}), Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), xs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, xs}), fs}}, xs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Val.all(e), Cd.Val.pap{k, d, xs}), Frames.whole(fs)}}, +xs => next.snoc(c2, e, Cd.Val.pap{k, d, xs}, fs))
        case Cd.Code.open{+a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.open(v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.open(v, c2, e, fs), v => Cd.Step.open(v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)), +v => {\{Cd.Val.con: +a3 => +b3 => (%env2(e, a3, b3) : {Cd.Step.next{Cd.State{Cd.Code.whole(c2), _, Frames.whole(fs)}} == Step.whole(Cd.Step.next{Cd.State{c2, Cd.Val.snoc(Cd.Val.snoc(e, a3), b3), fs}}) : Cd.Step}; {==}); \{Cd.Val.nil: {==}; \{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{}}}}}}}}}} : @v2: Cd.Val -> {Cd.Step.open(Val.all(v2), Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.open(v2, c2, e, fs)) : Cd.Step}}(v))
        case Cd.Code.split{+d, +a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.split(d, v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.split(d, v, c2, e, fs), v => Cd.Step.split(d, v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)), +v => {\{Cd.Val.tup: +q2 => +a4 => +b4 => (+s2 = {Cd.State{c2, Cd.Val.snoc(Cd.Val.snoc(e, a4), b4), fs} : Cd.State}; %dead(q2) : {Cd.Step.if(Cd.Bool.is_eq(d, _), Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Cd.Val.snoc(Val.all(e), Val.all(a4)), Val.all(b4)), Frames.whole(fs)}) == Step.whole(Cd.Step.if(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q2)), s2)) : Cd.Step}; %env2(e, a4, b4) : {Cd.Step.if(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q2)), Cd.State{Cd.Code.whole(c2), _, Frames.whole(fs)}) == Step.whole(Cd.Step.if(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q2)), s2)) : Cd.Step}; pass(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q2)), s2)); \{Cd.Val.nil: {==}; \{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.con: _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{}}}}}}}}}} : @v3: Cd.Val -> {Cd.Step.split(d, Val.all(v3), Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.split(d, v3, c2, e, fs)) : Cd.Step}}(v))
        case Cd.Code.unpair{+a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.unpair(v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.unpair(v, c2, e, fs), v => Cd.Step.unpair(v, Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)), +v => {\{Cd.Val.tup: +q3 => +a5 => +b5 => (+r = {Step.whole(Cd.Step.unpair(Cd.Val.tup{q3, a5, b5}, c2, e, fs)) : Cd.Step}; %dead(q3) : {Cd.Step.next{Cd.State{Cd.Code.whole(c2), Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(Val.all(e), Cd.Val.lab{Cd.Name.quan(_)}), Val.all(a5)), Val.all(b5)), Frames.whole(fs)}} == r : Cd.Step}; %env3(e, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q3))}, a5, b5) : {Cd.Step.next{Cd.State{Cd.Code.whole(c2), _, Frames.whole(fs)}} == r : Cd.Step}; {==}); \{Cd.Val.nil: {==}; \{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.con: _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{}}}}}}}}}} : @v4: Cd.Val -> {Cd.Step.unpair(Val.all(v4), Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.unpair(v4, c2, e, fs)) : Cd.Step}}(v))
        case Cd.Code.data{+a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)})) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)}), +v => (%is_data(v) : {Cd.Step.if(_, Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)}) == Step.whole(Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs})) : Cd.Step}; pass(Cd.Val.is_data(v), Cd.State{c2, e, fs})))
        case Cd.Code.mat{+a, +k, +h, +m}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.mat(v, k, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.mat(v, k, h, m, e, fs), v => Cd.Step.mat(v, k, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)), +v => {\{Cd.Val.lab: +j => By.bool(Sd.Name.is_eq(j, k), hit => {Cd.Step.pick(hit, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.pick(hit, h, m, e, fs)) : Cd.Step}, {==}, {==}); \{Cd.Val.nil: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.con: _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{}}}}}}}}}} : @v5: Cd.Val -> {Cd.Step.mat(Val.all(v5), k, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)) == Step.whole(Cd.Step.mat(v5, k, h, m, e, fs)) : Cd.Step}}(v))
        case Cd.Code.case{+a, +k, +n, +h, +m}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.case(v, k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.case(v, k, n, h, m, e, fs), v => Cd.Step.case(v, k, n, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)), +v => cases(v, k, n, h, m, e, fs))
        case Cd.Code.rfl{+a, +c2}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.rfl(v, Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)})) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), v => Cd.Step.rfl(v, Cd.State{Cd.Code.whole(c2), Val.all(e), Frames.whole(fs)}), +v => {\{Cd.Val.rfl: {==}; \{Cd.Val.nil: {==}; \{Cd.Val.lab: _ => {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.opq: {==}; \{Cd.Val.con: _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{}}}}}}}}}} : @v6: Cd.Val -> {Cd.Step.rfl(Val.all(v6), State.whole(Cd.State{c2, e, fs})) == Step.whole(Cd.Step.rfl(v6, Cd.State{c2, e, fs})) : Cd.Step}}(v))
        case Cd.Code.min{+a, +b}:
          %atom(ds, e, a) : {Cd.Step.with2(_, Cd.Atom.val(Defs.whole(ds), Val.all(e), b), x => y => Cd.Step.min(x, y, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          %atom(ds, e, b) : {Cd.Step.with2(Mb.all(Cd.Atom.val(ds, e, a)), _, x => y => Cd.Step.min(x, y, Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with2(Cd.Atom.val(ds, e, a), Cd.Atom.val(ds, e, b), x => y => Cd.Step.min(x, y, fs), x => y => Cd.Step.min(x, y, Frames.whole(fs)), +x => +y => {\{Cd.Val.lab: +i => \{Cd.Val.lab: +j2 => {\{Some: \{Bk.Term.Lab: +k3 => ret(Cd.Val.lab{k3}, fs); \{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rfl: {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}; \{None: {==}; \{}}} : @m2: Maybe<Bk.Term> -> {Cd.Step.min.of(m2, Frames.whole(fs)) == Step.whole(Cd.Step.min.of(m2, fs)) : Cd.Step}}(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j2})); \{Cd.Val.nil: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.con: _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{}}}}}}}}}}; \{Cd.Val.nil: b6 => {==}; \{Cd.Val.tup: _ => _ => _ => b6 => {==}; \{Cd.Val.rfl: b6 => {==}; \{Cd.Val.opq: b6 => {==}; \{Cd.Val.con: _ => _ => b6 => {==}; \{Cd.Val.fun: _ => _ => _ => b6 => {==}; \{Cd.Val.exp: _ => _ => b6 => {==}; \{Cd.Val.pap: _ => _ => _ => b6 => {==}; \{}}}}}}}}}} : @a6: Cd.Val -> @b6: Cd.Val -> {Cd.Step.min(Val.all(a6), Val.all(b6), Frames.whole(fs)) == Step.whole(Cd.Step.min(a6, b6, fs)) : Cd.Step}}(x, y))
        case Cd.Code.cut{+as, +c2}:
          %vals(ds, e, as) : {Cd.Step.with(_, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), vs, Frames.whole(fs)}}) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.vals(ds, e, as), vs => Cd.Step.next{Cd.State{c2, vs, fs}}, vs => Cd.Step.next{Cd.State{Cd.Code.whole(c2), vs, Frames.whole(fs)}}, +vs => {==})
        case Cd.Code.more{+a, +h, +m}:
          %atom(ds, e, a) : {Cd.Step.with(_, v => Cd.Step.more(v, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs))) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}
          with1(Cd.Atom.val(ds, e, a), v => Cd.Step.more(v, h, m, e, fs), v => Cd.Step.more(v, Cd.Code.whole(h), Cd.Code.whole(m), Val.all(e), Frames.whole(fs)), +v => more(v, h, m, e, fs))
        case Cd.Code.stuck{}:
          {==}

# Fine states
# -----------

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
          %vwords(a, False{}) : {Sp.Entry.words(Val.all(a), Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), env)) == Sp.Entry.words(a, _, Sp.Val.words(b, env)) : Nat}
          %vwords(b, env) : {Sp.Entry.words(Val.all(a), Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), env)) == Sp.Entry.words(a, Sp.Val.words(Val.all(a), False{}), _) : Nat}
          {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @a2: Cd.Val -> {Sp.Entry.words(Val.all(a2), Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), env)) == Sp.Entry.words(a2, Sp.Val.words(Val.all(a), False{}), Sp.Val.words(Val.all(b), env)) : Nat}}(a)
        case False{}:
          %vwords(a, env) : {Sp.List.words(Val.all(b), Sp.Val.words(Val.all(a), env), Sp.Val.words(Val.all(b), env)) == Sp.List.words(b, _, Sp.Val.words(b, env)) : Nat}
          %vwords(b, env) : {Sp.List.words(Val.all(b), Sp.Val.words(Val.all(a), env), Sp.Val.words(Val.all(b), env)) == Sp.List.words(b, Sp.Val.words(Val.all(a), env), _) : Nat}
          vwords.list(b, Sp.Val.words(Val.all(a), env), Sp.Val.words(Val.all(b), env))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.nil{}:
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
          %cwords(a, False{}) : {Sp.Entry.words(Cd.Val.whole(a), Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), env)) == Sp.Entry.words(a, _, Sp.Val.words(b, env)) : Nat}
          %cwords(b, env) : {Sp.Entry.words(Cd.Val.whole(a), Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), env)) == Sp.Entry.words(a, Sp.Val.words(Cd.Val.whole(a), False{}), _) : Nat}
          {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @a2: Cd.Val -> {Sp.Entry.words(Cd.Val.whole(a2), Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), env)) == Sp.Entry.words(a2, Sp.Val.words(Cd.Val.whole(a), False{}), Sp.Val.words(Cd.Val.whole(b), env)) : Nat}}(a)
        case False{}:
          %cwords(a, env) : {Sp.List.words(Cd.Val.whole(b), Sp.Val.words(Cd.Val.whole(a), env), Sp.Val.words(Cd.Val.whole(b), env)) == Sp.List.words(b, _, Sp.Val.words(b, env)) : Nat}
          %cwords(b, env) : {Sp.List.words(Cd.Val.whole(b), Sp.Val.words(Cd.Val.whole(a), env), Sp.Val.words(Cd.Val.whole(b), env)) == Sp.List.words(b, Sp.Val.words(Cd.Val.whole(a), env), _) : Nat}
          {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @b2: Cd.Val -> {Sp.List.words(Cd.Val.whole(b2), Sp.Val.words(Cd.Val.whole(a), env), Sp.Val.words(Cd.Val.whole(b), env)) == Sp.List.words(b2, Sp.Val.words(Cd.Val.whole(a), env), Sp.Val.words(Cd.Val.whole(b), env)) : Nat}}(b)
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
          some(Nat.add(Sp.Maybe.words(Cd.Atom.vals(Defs.whole(ds), Val.all(e), as)), Sp.Frames.words(Frames.whole(fs))), Nat.add(Sp.Maybe.words(Cd.Atom.vals(ds, e, as)), Sp.Frames.words(fs)), add2(Sp.Maybe.words(Cd.Atom.vals(Defs.whole(ds), Val.all(e), as)), Sp.Frames.words(Frames.whole(fs)), Sp.Maybe.words(Cd.Atom.vals(ds, e, as)), Sp.Frames.words(fs), (%vals(ds, e, as) : {Sp.Maybe.words(_) == Sp.Maybe.words(Cd.Atom.vals(ds, e, as)) : Nat}; mwords(Cd.Atom.vals(ds, e, as))), fwords(fs)))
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

def start(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>) -> {Nv.Book.start(sg, k) == Cd.Code.whole(Nv.Book.start(sg, k)) : Cd.Code}:
  %{\{Some: \{Nv.Sig.fun: _ => {==}; \{Nv.Sig.run: {==}; \{}}}; \{None: {==}; \{}}} : @g2: Maybe<&2, Nv.Sig> -> {Nv.Out.code(Nv.Ref.out(k, g2)) == Cd.Code.whole(Nv.Out.code(Nv.Ref.out(k, g2))) : Cd.Code}}(Nm.Trie.get(Nv.Sig, k, sg)) : {Nv.Book.start(sg, k) == Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], _}} : Cd.Code}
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
          +r = {Sp.Val.of(Pg.Program.word(1n+p, w)) : Cd.Val}
          %By.bool(b, b2 => {Sp.Val.of(Pg.Program.bit(b2)) == Val.all(Sp.Val.of(Pg.Program.bit(b2))) : Cd.Val}, {==}, {==}) : {r == Cd.Val.tup{Bk.Quan.Q1{}, l, Cd.Val.tup{Bk.Quan.Q1{}, _, Cd.Val.tup{Bk.Quan.Q1{}, Val.all(Sp.Val.of(Pg.Program.word(p, t))), u}}} : Cd.Val}
          %of.word(p, t) : {r == Cd.Val.tup{Bk.Quan.Q1{}, l, Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(Pg.Program.bit(b)), Cd.Val.tup{Bk.Quan.Q1{}, _, u}}} : Cd.Val}
          {==}

def of.bytes(i: List<&2, Word(8n)>) -> {Sp.Val.of(Pg.Program.bytes(i)) == Val.all(Sp.Val.of(Pg.Program.bytes(i))) : Cd.Val}:
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +l = {Cd.Val.lab{Pg.Program.name.con()} : Cd.Val}
      +u = {Cd.Val.lab{Pg.Program.name.unit()} : Cd.Val}
      +r = {Sp.Val.of(Pg.Program.bytes(i)) : Cd.Val}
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
