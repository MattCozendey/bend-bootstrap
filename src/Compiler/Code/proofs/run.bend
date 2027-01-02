# Kinds: a run stays well formed
# ==============================

import Base
import ../impl.bend as Cd
import ../spec.bend as Ks
import ./kinds.bend as K
import ./vals.bend as V
import ./step.bend as S

# Values that are there
# ---------------------

def with.wp(-v: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, -s: K.Shape, -f: Cd.Val -> Cd.Step, g: V.Got(v, kd, s), h: @+x: Cd.Val -> @w: K.Wf(x, kd, s) -> K.Wp(f(x), kd)) ->
  K.Wp(Cd.Step.with(v, f), kd):
  (+x, e, w) = g
  %Equal.sym(Maybe<&2, Cd.Val>, v, Some{x}, e) : K.Wp(Cd.Step.with(_, f), kd)
  h(x, w)

def with2.wp(-v: Maybe<&2, Cd.Val>, -u: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, -s: K.Shape, -t: K.Shape, -f: Cd.Val -> Cd.Val -> Cd.Step, g: V.Got(v, kd, s), k: V.Got(u, kd, t),
  h: @+x: Cd.Val -> @+y: Cd.Val -> @w: K.Wf(x, kd, s) -> @z: K.Wf(y, kd, t) -> K.Wp(f(x, y), kd)) -> K.Wp(Cd.Step.with2(v, u, f), kd):
  (+x, e, w) = g
  (+y, i, z) = k
  %Equal.sym(Maybe<&2, Cd.Val>, v, Some{x}, e) : K.Wp(Cd.Step.with2(_, u, f), kd)
  %Equal.sym(Maybe<&2, Cd.Val>, u, Some{y}, i) : K.Wp(Cd.Step.with2(Some{x}, _, f), kd)
  h(x, y, w, z)

# Steps
# -----

# a step of a well formed state gives one, or a well formed value
def step.wp(+kd: List<&2, Cd.Def>, s: Cd.State, +p: K.Dfs(kd, kd), w: K.Ws(s, kd)) -> K.Wp(Cd.State.step(kd, s), kd):
  match s:
    case Cd.State{c, +e, +fs}:
      match c:
        case Cd.Code.ret{+a}:
          (+ks, +r, +we, kc, h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{r}, v => Cd.Step.ret(v, fs), V.atom.wf(a, kd, e, ks, r, we, kc), +v => wv => S.ret.wp(v, fs, kd, r, wv, h))
        case Cd.Code.lit{+v}:
          (+ks, +r, +we, (kc, er), h) = w
          S.lit.wp(v, fs, kd, kc, S.fr.eq(fs, kd, r, er, h))
        case Cd.Code.eval{+a}:
          (+ks, +r, +we, (ka, er), h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Cd.Step.eval(v, fs), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), +v => wv => S.eval.wp(v, fs, kd, wv, S.fr.eq(fs, kd, r, er, h)))
        case Cd.Code.app{+d, +f, +x}:
          (+ks, +r, +we, (kf, kx, er), h) = w
          with2.wp(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, x), kd, K.Shape.one{K.Sort.term{}}, K.Shape.one{K.Sort.term{}}, g => y => Cd.Step.app(kd, d, g, y, fs), V.atom.wf(f, kd, e, ks, K.Sort.term{}, we, kf), V.atom.wf(x, kd, e, ks, K.Sort.term{}, we, kx),
            +g => +y => wg => wy => S.app.wp(kd, d, g, y, fs, p, wg, wy, S.fr.eq(fs, kd, r, er, h)))
        case Cd.Code.apply{+t, +f, +x}:
          (+ks, +r, +we, (kf, kx, er), h) = w
          with2.wp(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, x), kd, K.Shape.one{K.Sort.term{}}, K.Shape.one{K.Sort.list{}}, g => y => Cd.Step.apply(kd, t, g, y, fs), V.atom.wf(f, kd, e, ks, K.Sort.term{}, we, kf), V.atom.wf(x, kd, e, ks, K.Sort.list{}, we, kx),
            +g => +y => wg => wy => S.apply.wp(kd, t, g, y, fs, p, wg, wy, S.fr.eq(fs, kd, r, er, h)))
        case Cd.Code.call{+k, +as}:
          (+ks, +r, +we, (ka, er), h) = w
          with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.one{K.Sort.list{}}, vs => Cd.Step.call(Cd.Def.find(kd, k), vs, fs), V.terms.wf(as, kd, e, ks, we, ka),
            +vs => wv => S.call.wp(Cd.Def.find(kd, k), vs, fs, kd, S.found(kd, kd, k, p), wv, S.fr.eq(fs, kd, r, er, h)))
        case Cd.Code.jump{+k}:
          (+ks, +r, +we, er, h) = w
          S.jump.wp(Cd.Def.find(kd, k), fs, kd, S.found(kd, kd, k, p), S.fr.eq(fs, kd, r, er, h))
        case Cd.Code.push{+f, +as, +c2}:
          (+ks, +r, +we, kc, h) = w
          {\{Tuple: +vs2 => \{Tuple: ev => \{Tuple: +k2 => \{Tuple: +kc2 => +kf2 => with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs2}, xs2 => Cd.Step.next{Cd.State{c2, e, Con{Cd.Frame{f, xs2}, fs}}}, V.atoms.wf(as, kd, e, ks, vs2, we, ev), +xs2 => wx2 => (ks, k2, we, kc2, (vs2, r, wx2, kf2, h))); \{}}; \{}}; \{}}; \{}} : @q2: V.Sorted(K.Atoms.sorts(as, kd, ks), vs3 => Sigma<&2, &2, K.Sort, k3 => K.P2(K.Kd(c2, kd, ks, k3), K.Kd(f, kd, K.Sorts.snoc(vs3, k3), r))>) -> K.Wp(Cd.State.step(kd, Cd.State{Cd.Code.push{f, as, c2}, e, fs}), kd)}(V.with.inv(K.Atoms.sorts(as, kd, ks), vs => Sigma<&2, &2, K.Sort, k => K.P2(K.Kd(c2, kd, ks, k), K.Kd(f, kd, K.Sorts.snoc(vs, k), r))>, kc))
        case Cd.Code.tup{+q, +a, +b, +c2}:
          (+ks, +r, +we, (ka, kb, +kc), +h) = w
          with2.wp(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), kd, K.Shape.one{K.Sort.term{}}, K.Shape.one{K.Sort.term{}}, x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}},
            V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), V.atom.wf(b, kd, e, ks, K.Sort.term{}, we, kb),
            +x => +y => wx => wy => (K.Sorts.snoc(ks, K.Sort.term{}), r, V.snoc.wf(e, Cd.Val.tup{q, x, y}, kd, ks, K.Sort.term{}, we, (wx, wy)), kc, h))
        case Cd.Code.con{+a, +b, +c2}:
          (+ks, +r, +we, (ka, kb, +kc), +h) = w
          with2.wp(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), kd, K.Shape.one{K.Sort.term{}}, K.Shape.one{K.Sort.list{}}, x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}},
            V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), V.atom.wf(b, kd, e, ks, K.Sort.list{}, we, kb),
            +x => +y => wx => wy => (K.Sorts.snoc(ks, K.Sort.list{}), r, V.snoc.wf(e, Cd.Val.con{x, y}, kd, ks, K.Sort.list{}, we, (wx, wy)), kc, h))
        case Cd.Code.clo{+d, +f, +as, +c2}:
          (+ks, +r, +we, (kf, kc), h) = w
          {\{Tuple: +vs4 => \{Tuple: ev2 => +kf3 => with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs4}, xs3 => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.fun{d, f, xs3}), fs}}, V.atoms.wf(as, kd, e, ks, vs4, we, ev2), +xs3 => wx3 => (K.Sorts.snoc(ks, K.Sort.term{}), r, V.snoc.wf(e, Cd.Val.fun{d, f, xs3}, kd, ks, K.Sort.term{}, we, (vs4, wx3, kf3)), kc, h)); \{}}; \{}} : @q3: (V.Sorted(K.Atoms.sorts(as, kd, ks), {vs5 => K.Kd(f, kd, K.Sorts.snoc(vs5, K.Sort.term{}), K.Sort.term{}) : List<&2, K.Sort> -> Data})) -> K.Wp(Cd.State.step(kd, Cd.State{Cd.Code.clo{d, f, as, c2}, e, fs}), kd)}(V.with.inv(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(f, kd, K.Sorts.snoc(vs, K.Sort.term{}), K.Sort.term{}) : List<&2, K.Sort> -> Data}, kf))
        case Cd.Code.exp{+f, +as, +c2}:
          (+ks, +r, +we, (kf, kc), h) = w
          {\{Tuple: +vs6 => \{Tuple: ev3 => +kf4 => with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs6}, xs4 => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.exp{f, xs4}), fs}}, V.atoms.wf(as, kd, e, ks, vs6, we, ev3), +xs4 => wx4 => (K.Sorts.snoc(ks, K.Sort.term{}), r, V.snoc.wf(e, Cd.Val.exp{f, xs4}, kd, ks, K.Sort.term{}, we, (vs6, wx4, kf4)), kc, h)); \{}}; \{}} : @q4: (V.Sorted(K.Atoms.sorts(as, kd, ks), {vs7 => K.Kd(f, kd, vs7, K.Sort.term{}) : List<&2, K.Sort> -> Data})) -> K.Wp(Cd.State.step(kd, Cd.State{Cd.Code.exp{f, as, c2}, e, fs}), kd)}(V.with.inv(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(f, kd, vs, K.Sort.term{}) : List<&2, K.Sort> -> Data}, kf))
        case Cd.Code.pap{+k, +d, +a, +c2}:
          (+ks, +r, +we, (ka, +kc), +h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.list{}}, xs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.pap{k, d, xs}), fs}}, V.atom.wf(a, kd, e, ks, K.Sort.list{}, we, ka),
            +xs => wx => (K.Sorts.snoc(ks, K.Sort.term{}), r, V.snoc.wf(e, Cd.Val.pap{k, d, xs}, kd, ks, K.Sort.term{}, we, wx), kc, h))
        case Cd.Code.open{+a, +c2}:
          (+ks, +r, +we, (ka, kc), h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.list{}}, v => Cd.Step.open(v, c2, e, fs), V.atom.wf(a, kd, e, ks, K.Sort.list{}, we, ka), +v => wv => S.open.wp(v, c2, e, fs, kd, ks, r, wv, we, kc, h))
        case Cd.Code.split{+d, +a, +c2}:
          (+ks, +r, +we, (ka, kc), h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Cd.Step.split(d, v, c2, e, fs), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), +v => wv => S.split.wp(d, v, c2, e, fs, kd, ks, r, wv, we, kc, h))
        case Cd.Code.unpair{+a, +c2}:
          (+ks, +r, +we, (ka, kc), h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Cd.Step.unpair(v, c2, e, fs), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), +v => wv => S.unpair.wp(v, c2, e, fs, kd, ks, r, wv, we, kc, h))
        case Cd.Code.data{+a, +c2}:
          (+ks, +r, +we, (ka, +kc), +h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, e, fs}), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka),
            +v => wv => S.if.wp(Cd.Val.is_data(v), Cd.State{c2, e, fs}, kd, (ks, r, we, kc, h)))
        case Cd.Code.mat{+a, +k, +c2, +m}:
          (+ks, +r, +we, (ka, kc, km), h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Cd.Step.mat(v, k, c2, m, e, fs), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), +v => wv => S.mat.wp(v, k, c2, m, e, fs, kd, ks, r, we, kc, km, h))
        case Cd.Code.case{+a, +k, +n, +c2, +m}:
          (+ks, +r, +we, (ka, kc, km), h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Cd.Step.case(v, k, n, c2, m, e, fs), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka),
            +v => wv => S.case.wp(v, k, n, c2, m, e, fs, kd, ks, r, wv, we, kc, km, h))
        case Cd.Code.rfl{+a, +c2}:
          (+ks, +r, +we, (ka, +kc), +h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), +v => wv => S.rfl.wp(v, Cd.State{c2, e, fs}, kd, (ks, r, we, kc, h)))
        case Cd.Code.min{+a, +b}:
          (+ks, +r, +we, (ka, kb, er), h) = w
          with2.wp(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), kd, K.Shape.one{K.Sort.term{}}, K.Shape.one{K.Sort.term{}}, x => y => Cd.Step.min(x, y, fs), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), V.atom.wf(b, kd, e, ks, K.Sort.term{}, we, kb),
            +x => +y => wx => wy => S.min.wp(x, y, fs, kd, S.fr.eq(fs, kd, r, er, h)))
        case Cd.Code.cut{+as, +c2}:
          (+ks, +r, +we, kc, h) = w
          {\{Tuple: +vs8 => \{Tuple: ev4 => +kc3 => with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs8}, xs5 => Cd.Step.next{Cd.State{c2, xs5, fs}}, V.atoms.wf(as, kd, e, ks, vs8, we, ev4), +xs5 => wx5 => (vs8, r, wx5, kc3, h)); \{}}; \{}} : @q5: (V.Sorted(K.Atoms.sorts(as, kd, ks), {vs9 => K.Kd(c2, kd, vs9, r) : List<&2, K.Sort> -> Data})) -> K.Wp(Cd.State.step(kd, Cd.State{Cd.Code.cut{as, c2}, e, fs}), kd)}(V.with.inv(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(c2, kd, vs, r) : List<&2, K.Sort> -> Data}, kc))
        case Cd.Code.more{+a, +c2, +m}:
          (+ks, +r, +we, (ka, kc, km), h) = w
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.list{}}, v => Cd.Step.more(v, c2, m, e, fs), V.atom.wf(a, kd, e, ks, K.Sort.list{}, we, ka), +v => wv => S.more.wp(v, c2, m, e, fs, kd, ks, r, we, kc, km, h))
        case Cd.Code.stuck{}:
          Unit{}

# Runs
# ----

# each place of a run from a well formed place is well formed
def run.wp(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: K.Dfs(kd, kd), w: K.Wp(s, kd)) -> K.Wp(Cd.State.run(n, kd, s), kd):
  match n s:
    case 0n _:
      w
    case 1n+m Cd.Step.next{+t}:
      run.wp(m, kd, Cd.State.step(kd, t), p, step.wp(kd, t, p, w))
    case 1n+_ Cd.Step.done{_}:
      w
    case 1n+_ Cd.Step.stuck{}:
      w
    case 1n+_ Cd.Step.wrong{}:
      w
