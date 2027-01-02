# Kinds: a well formed state is fine
# ==================================

import Base
import ../impl.bend as Cd
import ../spec.bend as Ks
import ./kinds.bend as K
import ./vals.bend as V
import ./step.bend as S
import ./run.bend as R
import ../../../Shared/proofs/split.bend as By

# Values
# ------

def term.is(v: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(v, kd, K.Shape.one{K.Sort.term{}})) -> K.True(Ks.Val.is_term(v)):
  match v:
    case Cd.Val.nil{}:
      Empty.absurd(K.True(False{}), w)
    case Cd.Val.con{_, _}:
      Empty.absurd(K.True(False{}), w)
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

def and.i(a: Bool, -b: Bool, h: K.True(a), g: K.True(b)) -> K.True(Bool.and(a, b)):
  match a:
    case True{}:
      g
    case False{}:
      h

def terms.are(v: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(v, kd, K.Shape.one{K.Sort.list{}})) -> K.True(Ks.Val.are_terms(v)):
  match v:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+a, +b}:
      (wa, wb) = w
      and.i(Ks.Val.is_term(a), Ks.Val.are_terms(b), term.is(a, kd, wa), terms.are(b, kd, wb))
    case Cd.Val.lab{_}:
      Empty.absurd(K.True(False{}), w)
    case Cd.Val.rfl{}:
      Empty.absurd(K.True(False{}), w)
    case Cd.Val.opq{}:
      Empty.absurd(K.True(False{}), w)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(K.True(False{}), w)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(K.True(False{}), w)
    case Cd.Val.exp{_, _}:
      Empty.absurd(K.True(False{}), w)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(K.True(False{}), w)

# Atoms
# -----

def holds(-v: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, -s: K.Shape, -f: Cd.Val -> Bool, g: V.Got(v, kd, s), h: @+x: Cd.Val -> @w: K.Wf(x, kd, s) -> K.True(f(x))) -> K.True(Ks.Maybe.holds(v, f)):
  (+x, e, w) = g
  %Equal.sym(Maybe<&2, Cd.Val>, v, Some{x}, e) : K.True(Ks.Maybe.holds(_, f))
  h(x, w)

def atom.term(+a: Cd.Atom, +kd: List<&2, Cd.Def>, +e: Cd.Val, +ks: List<&2, K.Sort>, we: K.Wf(e, kd, K.Shape.env{ks}), h: K.As(a, kd, ks, K.Sort.term{})) -> K.True(Ks.Atom.is_term(kd, e, a)):
  holds(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Ks.Val.is_term(v), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, h), +v => w => term.is(v, kd, w))

def atom.list(+a: Cd.Atom, +kd: List<&2, Cd.Def>, +e: Cd.Val, +ks: List<&2, K.Sort>, we: K.Wf(e, kd, K.Shape.env{ks}), h: K.As(a, kd, ks, K.Sort.list{})) -> K.True(Ks.Atom.is_list(kd, e, a)):
  holds(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.list{}}, v => Ks.Val.is_list(v), V.atom.wf(a, kd, e, ks, K.Sort.list{}, we, h), +v => w => {\{Cd.Val.nil: w2 => {==}; \{Cd.Val.con: _ => _ => w2 => {==}; \{Cd.Val.lab: _ => w2 => Empty.absurd(K.True(False{}), w2); \{Cd.Val.rfl: w2 => Empty.absurd(K.True(False{}), w2); \{Cd.Val.opq: w2 => Empty.absurd(K.True(False{}), w2); \{Cd.Val.tup: _ => _ => _ => w2 => Empty.absurd(K.True(False{}), w2); \{Cd.Val.fun: _ => _ => _ => w2 => Empty.absurd(K.True(False{}), w2); \{Cd.Val.exp: _ => _ => w2 => Empty.absurd(K.True(False{}), w2); \{Cd.Val.pap: _ => _ => _ => w2 => Empty.absurd(K.True(False{}), w2); \{}}}}}}}}}} : @v2: Cd.Val -> @w2: K.Wf(v2, kd, K.Shape.one{K.Sort.list{}}) -> K.True(Ks.Val.is_list(v2))}(v, w))

def atom.terms(+a: Cd.Atom, +kd: List<&2, Cd.Def>, +e: Cd.Val, +ks: List<&2, K.Sort>, we: K.Wf(e, kd, K.Shape.env{ks}), h: K.As(a, kd, ks, K.Sort.list{})) -> K.True(Ks.Atom.are_terms(kd, e, a)):
  holds(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.list{}}, v => Ks.Val.are_terms(v), V.atom.wf(a, kd, e, ks, K.Sort.list{}, we, h), +v => w => terms.are(v, kd, w))

# States
# ------

def sort.is(k: K.Sort) -> Type:
  match k:
    case K.Sort.term{}:
      Unit
    case K.Sort.list{}:
      Empty

def ws.fine(+kd: List<&2, Cd.Def>, s: Cd.State, w: K.Ws(s, kd)) -> K.True(Ks.State.is_fine(kd, s)):
  match s:
    case Cd.State{c, +e, +fs}:
      match c:
        case Cd.Code.ret{+a}:
          (+ks, r, we, kc, h) = w
          {\{K.Sort.term: h4 => hf2 => By.bool(Ks.Atom.is_term(kd, e, a), a3 => @h2: K.True(a3) -> K.True(Bool.or(a3, Bool.and(Ks.Frames.wait(fs), Ks.Atom.are_terms(kd, e, a)))), h2 => {==}, h2 => S.no(K.True(Bool.and(Ks.Frames.wait(fs), Ks.Atom.are_terms(kd, e, a))), h2))(atom.term(a, kd, e, ks, we, h4)); \{K.Sort.list: h4 => hf2 => By.bool(Ks.Atom.is_term(kd, e, a), a2 => K.True(Bool.or(a2, Bool.and(Ks.Frames.wait(fs), Ks.Atom.are_terms(kd, e, a)))), {==}, and.i(Ks.Frames.wait(fs), Ks.Atom.are_terms(kd, e, a), {\{Nil: h3 => Empty.absurd(K.True(False{}), (%h3 : sort.is(_); Unit{} : Empty)); \{Con: _ => _ => h3 => {==}; \{}}} : @fs2: List<&2, Cd.Frame> -> @h3: K.Fr(fs2, kd, K.Sort.list{}) -> K.True(Ks.Frames.wait(fs2))}(fs, hf2), atom.terms(a, kd, e, ks, we, h4))); \{}}} : @r2: K.Sort -> @h4: K.As(a, kd, ks, r2) -> @hf2: K.Fr(fs, kd, r2) -> K.True(Bool.or(Ks.Atom.is_term(kd, e, a), Bool.and(Ks.Frames.wait(fs), Ks.Atom.are_terms(kd, e, a))))}(r, kc, h)
        case Cd.Code.lit{_}:
          (_, _, _, (kc, _), _) = w
          kc
        case Cd.Code.eval{+a}:
          (+ks, _, we, (ka, _), _) = w
          atom.term(a, kd, e, ks, we, ka)
        case Cd.Code.app{_, +f, +x}:
          (+ks, _, +we, (kf, kx, _), _) = w
          and.i(Ks.Atom.is_term(kd, e, f), Ks.Atom.is_term(kd, e, x), atom.term(f, kd, e, ks, we, kf), atom.term(x, kd, e, ks, we, kx))
        case Cd.Code.apply{_, +f, +x}:
          (+ks, _, +we, (kf, kx, _), _) = w
          and.i(Ks.Atom.is_term(kd, e, f), Ks.Atom.are_terms(kd, e, x), atom.term(f, kd, e, ks, we, kf), atom.terms(x, kd, e, ks, we, kx))
        case Cd.Code.call{_, +as}:
          (+ks, _, we, (ka, _), _) = w
          holds(Cd.Atom.vals(kd, e, as), kd, K.Shape.one{K.Sort.list{}}, v => Ks.Val.are_terms(v), V.terms.wf(as, kd, e, ks, we, ka), +v => wv => terms.are(v, kd, wv))
        case Cd.Code.jump{_}:
          {==}
        case Cd.Code.push{_, _, _}:
          {==}
        case Cd.Code.tup{_, +a, +b, _}:
          (+ks, _, +we, (ka, kb, _), _) = w
          and.i(Ks.Atom.is_term(kd, e, a), Ks.Atom.is_term(kd, e, b), atom.term(a, kd, e, ks, we, ka), atom.term(b, kd, e, ks, we, kb))
        case Cd.Code.con{+a, +b, _}:
          (+ks, _, +we, (ka, kb, _), _) = w
          and.i(Ks.Atom.is_term(kd, e, a), Ks.Atom.is_list(kd, e, b), atom.term(a, kd, e, ks, we, ka), atom.list(b, kd, e, ks, we, kb))
        case Cd.Code.clo{_, _, _, _}:
          {==}
        case Cd.Code.exp{_, _, _}:
          {==}
        case Cd.Code.pap{_, _, +a, _}:
          (+ks, _, we, (ka, _), _) = w
          atom.terms(a, kd, e, ks, we, ka)
        case Cd.Code.open{+a, _}:
          (+ks, _, we, (ka, _), _) = w
          atom.list(a, kd, e, ks, we, ka)
        case Cd.Code.split{_, +a, _}:
          (+ks, _, we, (ka, _), _) = w
          atom.term(a, kd, e, ks, we, ka)
        case Cd.Code.unpair{+a, _}:
          (+ks, _, we, (ka, _), _) = w
          atom.term(a, kd, e, ks, we, ka)
        case Cd.Code.data{+a, _}:
          (+ks, _, we, (ka, _), _) = w
          atom.term(a, kd, e, ks, we, ka)
        case Cd.Code.mat{+a, _, _, _}:
          (+ks, _, we, (ka, _, _), _) = w
          atom.term(a, kd, e, ks, we, ka)
        case Cd.Code.case{+a, _, _, _, _}:
          (+ks, _, we, (ka, _, _), _) = w
          atom.term(a, kd, e, ks, we, ka)
        case Cd.Code.rfl{+a, _}:
          (+ks, _, we, (ka, _), _) = w
          atom.term(a, kd, e, ks, we, ka)
        case Cd.Code.min{+a, +b}:
          (+ks, _, +we, (ka, kb, _), _) = w
          and.i(Ks.Atom.is_term(kd, e, a), Ks.Atom.is_term(kd, e, b), atom.term(a, kd, e, ks, we, ka), atom.term(b, kd, e, ks, we, kb))
        case Cd.Code.cut{_, _}:
          {==}
        case Cd.Code.more{+a, _, _}:
          (+ks, _, we, (ka, _, _), _) = w
          atom.list(a, kd, e, ks, we, ka)
        case Cd.Code.stuck{}:
          {==}

# Runs
# ----

# each state of a run from a well formed place is fine
def run.fine(+n: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, +t: Cd.State, p: K.Dfs(kd, kd), w: K.Wp(s, kd), h: {Cd.State.run(n, kd, s) == Cd.Step.next{t} : Cd.Step}) -> K.True(Ks.State.is_fine(kd, t)):
  ws.fine(kd, t, (%h : K.Wp(_, kd); R.run.wp(n, kd, s, p, w) : K.Ws(t, kd)))
