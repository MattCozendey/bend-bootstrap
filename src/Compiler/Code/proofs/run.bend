# Kinds: a run stays well formed
# ==============================

import Base
import ../impl.bend as Cd
import ../spec.bend as Ks
import ./kinds.bend as K
import ./vals.bend as V
import ./step.bend as S
import ../../../Shared/proofs/kit.bend as K1
import ../../Drive/proofs/terms.bend as Te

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

def cut.wp(+as: List<&2, Cd.Atom>, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort, +we: K.Wf(e, kd, K.Shape.env{ks}),
  q: V.Sorted(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(c, kd, vs, r) : List<&2, K.Sort> -> Data}), +h: K.Fr(fs, kd, r)) -> K.Wp(Cd.State.step(kd, Cd.State{Cd.Code.cut{as, c}, e, fs}), kd):
  (+vs, ev, +kc) = q
  with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs}, xs => Cd.Step.next{Cd.State{c, xs, fs}}, V.atoms.wf(as, kd, e, ks, vs, we, ev), +xs => wx => (vs, r, wx, kc, h))

def exp.wp(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort, +we: K.Wf(e, kd, K.Shape.env{ks}),
  q: V.Sorted(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(f, kd, vs, K.Sort.term{}) : List<&2, K.Sort> -> Data}), +kc: K.Kd(c, kd, K.Sorts.snoc(ks, K.Sort.term{}), r), +h: K.Fr(fs, kd, r)) ->
  K.Wp(Cd.State.step(kd, Cd.State{Cd.Code.exp{f, as, c}, e, fs}), kd):
  (+vs, ev, +kf) = q
  with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs}, xs => Cd.Step.next{Cd.State{c, Cd.Val.snoc(e, Cd.Val.exp{f, xs}), fs}}, V.atoms.wf(as, kd, e, ks, vs, we, ev),
    +xs => wx => (K.Sorts.snoc(ks, K.Sort.term{}), r, V.snoc.wf(e, Cd.Val.exp{f, xs}, kd, ks, K.Sort.term{}, we, (vs, wx, kf)), kc, h))

def clo.wp(+d: Bool, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort, +we: K.Wf(e, kd, K.Shape.env{ks}),
  q: V.Sorted(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(f, kd, K.Sorts.snoc(vs, K.Sort.term{}), K.Sort.term{}) : List<&2, K.Sort> -> Data}), +kc: K.Kd(c, kd, K.Sorts.snoc(ks, K.Sort.term{}), r), +h: K.Fr(fs, kd, r)) ->
  K.Wp(Cd.State.step(kd, Cd.State{Cd.Code.clo{d, f, as, c}, e, fs}), kd):
  (+vs, ev, +kf) = q
  with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs}, xs => Cd.Step.next{Cd.State{c, Cd.Val.snoc(e, Cd.Val.fun{d, f, xs}), fs}}, V.atoms.wf(as, kd, e, ks, vs, we, ev),
    +xs => wx => (K.Sorts.snoc(ks, K.Sort.term{}), r, V.snoc.wf(e, Cd.Val.fun{d, f, xs}, kd, ks, K.Sort.term{}, we, (vs, wx, kf)), kc, h))

# Codes in codes
# --------------

def push.wp(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort, +we: K.Wf(e, kd, K.Shape.env{ks}),
  q: V.Sorted(K.Atoms.sorts(as, kd, ks), vs => Sigma<&2, &2, K.Sort, k => K.P2(K.Kd(c, kd, ks, k), K.Kd(f, kd, K.Sorts.snoc(vs, k), r))>), +h: K.Fr(fs, kd, r)) ->
  K.Wp(Cd.State.step(kd, Cd.State{Cd.Code.push{f, as, c}, e, fs}), kd):
  (+vs, ev, +k, +kc, +kf) = q
  with.wp(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs}, xs => Cd.Step.next{Cd.State{c, e, Con{Cd.Frame{f, xs}, fs}}}, V.atoms.wf(as, kd, e, ks, vs, we, ev),
    +xs => wx => (ks, k, we, kc, (vs, r, wx, kf, h)))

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
          push.wp(f, as, c2, e, fs, kd, ks, r, we,
            V.with.inv(K.Atoms.sorts(as, kd, ks), vs => Sigma<&2, &2, K.Sort, k => K.P2(K.Kd(c2, kd, ks, k), K.Kd(f, kd, K.Sorts.snoc(vs, k), r))>, kc), h)
        case Cd.Code.tup{+q, +a, +b, +c2}:
          (+ks, +r, +we, (ka, kb, kc_c), h_ccc) = w
          +h = {h_ccc : K.Fr(fs, kd, r)}
          +kc = {kc_c : K.Kd(c2, kd, K.Sorts.snoc(ks, K.Sort.term{}), r)}
          with2.wp(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), kd, K.Shape.one{K.Sort.term{}}, K.Shape.one{K.Sort.term{}}, x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.tup{q, x, y}), fs}},
            V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), V.atom.wf(b, kd, e, ks, K.Sort.term{}, we, kb),
            +x => +y => wx => wy => (K.Sorts.snoc(ks, K.Sort.term{}), r, V.snoc.wf(e, Cd.Val.tup{q, x, y}, kd, ks, K.Sort.term{}, we, (wx, wy)), kc, h))
        case Cd.Code.con{+a, +b, +c2}:
          (+ks, +r, +we, (ka, kb, kc_cccc), h_c) = w
          +kc = {kc_cccc : K.Kd(c2, kd, K.Sorts.snoc(ks, K.Sort.list{}), r)}
          +h = {h_c : K.Fr(fs, kd, r)}
          with2.wp(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), kd, K.Shape.one{K.Sort.term{}}, K.Shape.one{K.Sort.list{}}, x => y => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(e, Cd.Val.con{x, y}), fs}},
            V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), V.atom.wf(b, kd, e, ks, K.Sort.list{}, we, kb),
            +x => +y => wx => wy => (K.Sorts.snoc(ks, K.Sort.list{}), r, V.snoc.wf(e, Cd.Val.con{x, y}, kd, ks, K.Sort.list{}, we, (wx, wy)), kc, h))
        case Cd.Code.clo{+d, +f, +as, +c2}:
          (+ks, +r, +we, (kf, kc), h) = w
          clo.wp(d, f, as, c2, e, fs, kd, ks, r, we,
            V.with.inv(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(f, kd, K.Sorts.snoc(vs, K.Sort.term{}), K.Sort.term{}) : List<&2, K.Sort> -> Data}, kf), kc, h)
        case Cd.Code.exp{+f, +as, +c2}:
          (+ks, +r, +we, (kf, kc), h) = w
          exp.wp(f, as, c2, e, fs, kd, ks, r, we, V.with.inv(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(f, kd, vs, K.Sort.term{}) : List<&2, K.Sort> -> Data}, kf), kc, h)
        case Cd.Code.pap{+k, +d, +a, +c2}:
          (+ks, +r, +we, (ka, kc_cc), h_cccc) = w
          +h = {h_cccc : K.Fr(fs, kd, r)}
          +kc = {kc_cc : K.Kd(c2, kd, K.Sorts.snoc(ks, K.Sort.term{}), r)}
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
          (+ks, +r, +we, (ka, kc_ccccc), h_cc) = w
          +kc = {kc_ccccc : K.Kd(c2, kd, ks, r)}
          +h = {h_cc : K.Fr(fs, kd, r)}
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
          (+ks, +r, +we, (ka, kc_ccc), h_ccccc) = w
          +h = {h_ccccc : K.Fr(fs, kd, r)}
          +kc = {kc_ccc : K.Kd(c2, kd, ks, r)}
          with.wp(Cd.Atom.val(kd, e, a), kd, K.Shape.one{K.Sort.term{}}, v => Cd.Step.rfl(v, Cd.State{c2, e, fs}), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), +v => wv => S.rfl.wp(v, Cd.State{c2, e, fs}, kd, (ks, r, we, kc, h)))
        case Cd.Code.min{+a, +b}:
          (+ks, +r, +we, (ka, kb, er), h) = w
          with2.wp(Cd.Atom.val(kd, e, a), Cd.Atom.val(kd, e, b), kd, K.Shape.one{K.Sort.term{}}, K.Shape.one{K.Sort.term{}}, x => y => Cd.Step.min(x, y, fs), V.atom.wf(a, kd, e, ks, K.Sort.term{}, we, ka), V.atom.wf(b, kd, e, ks, K.Sort.term{}, we, kb),
            +x => +y => wx => wy => S.min.wp(x, y, fs, kd, S.fr.eq(fs, kd, r, er, h)))
        case Cd.Code.cut{+as, +c2}:
          (+ks, +r, +we, kc, h) = w
          cut.wp(as, c2, e, fs, kd, ks, r, we, V.with.inv(K.Atoms.sorts(as, kd, ks), {vs => K.Kd(c2, kd, vs, r) : List<&2, K.Sort> -> Data}, kc), h)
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
