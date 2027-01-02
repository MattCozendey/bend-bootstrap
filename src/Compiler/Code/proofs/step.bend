# Kinds: a step keeps a state well formed
# =======================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../impl.bend as Cd
import ../spec.bend as Ks
import ./kinds.bend as K
import ./vals.bend as V
import ../../../Shared/proofs/split.bend as By

# Tools
# -----

def bool.is(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def no(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : bool.is(_); Unit{} : Empty))

def fr.eq(-fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, -r: K.Sort, e: K.Term(r), h: K.Fr(fs, kd, r)) -> K.Fr(fs, kd, K.Sort.term{}):
  %Equal.sym(K.Sort, K.Sort.term{}, r, e) : K.Fr(fs, kd, _)
  h

# Values that a block ends with
# -----------------------------

def ret.wp(+v: Cd.Val, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, +r: K.Sort, w: K.Wf(v, kd, K.Shape.one{r}), h: K.Fr(fs, kd, r)) -> K.Wp(Cd.Step.ret(v, fs), kd):
  match fs:
    case Nil{}:
      V.one.eq(v, kd, r, K.Sort.term{}, Equal.sym(K.Sort, K.Sort.term{}, r, h), w)
    case Con{Cd.Frame{_, +vs}, _}:
      (+ks, k, wv, kf, hr) = h
      (K.Sorts.snoc(ks, r), k, V.snoc.wf(vs, v, kd, ks, r, wv, w), kf, hr)

def lit.wp(v: Cd.Val, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, c: K.True(Ks.Val.is_const(v)), h: K.Fr(fs, kd, K.Sort.term{})) -> K.Wp(Cd.Step.lit(v, fs), kd):
  match v:
    case Cd.Val.lab{+k}:
      ret.wp(v, fs, kd, K.Sort.term{}, Unit{}, h)
    case Cd.Val.rfl{}:
      ret.wp(v, fs, kd, K.Sort.term{}, Unit{}, h)
    case Cd.Val.tup{_, +a, +b}:
      +c2 = c
      (Nil{}, K.Sort.term{}, Unit{}, (By.bool(Ks.Val.is_const(a), a2 => @h2: K.True(Bool.and(a2, Ks.Val.is_const(b))) -> K.True(a2), h2 => {==}, h2 => h2)(c2), {==}),
        (Nil{}, K.Sort.term{}, Unit{}, (K.Sort.term{}, (By.bool(Ks.Val.is_const(a), a3 => @h3: K.True(Bool.and(a3, Ks.Val.is_const(b))) -> K.True(Ks.Val.is_const(b)), h3 => h3, h3 => no(K.True(Ks.Val.is_const(b)), h3))(c2), {==}), ({==}, {==}, {==})), h))
    case Cd.Val.opq{}:
      no(K.Wp(Cd.Step.ret(v, fs), kd), c)
    case Cd.Val.fun{+d, +f, +vs}:
      no(K.Wp(Cd.Step.ret(v, fs), kd), c)
    case Cd.Val.exp{+f, +vs}:
      no(K.Wp(Cd.Step.ret(v, fs), kd), c)
    case Cd.Val.pap{+k, +d, +vs}:
      no(K.Wp(Cd.Step.ret(v, fs), kd), c)
    case Cd.Val.nil{}:
      no(K.Wp(Cd.Step.ret(v, fs), kd), c)
    case Cd.Val.con{+a, +b}:
      no(K.Wp(Cd.Step.ret(v, fs), kd), c)

def eval.tup(dead: Bool, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, wa: K.Wf(a, kd, K.Shape.one{K.Sort.term{}}), wb: K.Wf(b, kd, K.Shape.one{K.Sort.term{}}),
  h: K.Fr(fs, kd, K.Sort.term{})) -> K.Wp(Cd.Step.eval.tup(dead, q, a, b, fs), kd):
  match dead:
    case True{}:
      ([K.Sort.term{}], K.Sort.term{}, (wb, Unit{}), ({==}, {==}), ([K.Sort.term{}], K.Sort.term{}, (wa, Unit{}), ({==}, {==}, {==}), h))
    case False{}:
      ([K.Sort.term{}], K.Sort.term{}, (wa, Unit{}), ({==}, {==}),
        ([K.Sort.term{}], K.Sort.term{}, (wb, Unit{}), (K.Sort.term{}, ({==}, {==}), ({==}, {==}, {==})), h))

def eval.wp(v: Cd.Val, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, w: K.Wf(v, kd, K.Shape.one{K.Sort.term{}}), h: K.Fr(fs, kd, K.Sort.term{})) -> K.Wp(Cd.Step.eval(v, fs), kd):
  match v:
    case Cd.Val.exp{_, _}:
      (ks, wv, kf) = w
      (ks, K.Sort.term{}, wv, kf, h)
    case Cd.Val.tup{+q, +a, +b}:
      (wa, wb) = w
      eval.tup(Cd.Quan.is_dead(q), q, a, b, fs, kd, wa, wb, h)
    case Cd.Val.lab{+k}:
      ret.wp(v, fs, kd, K.Sort.term{}, w, h)
    case Cd.Val.rfl{}:
      ret.wp(v, fs, kd, K.Sort.term{}, w, h)
    case Cd.Val.opq{}:
      ret.wp(v, fs, kd, K.Sort.term{}, w, h)
    case Cd.Val.fun{+d, +f, +vs}:
      ret.wp(v, fs, kd, K.Sort.term{}, w, h)
    case Cd.Val.pap{+k, +d, +vs}:
      ret.wp(v, fs, kd, K.Sort.term{}, w, h)
    case Cd.Val.nil{}:
      Empty.absurd(K.Wp(Cd.Step.ret(v, fs), kd), w)
    case Cd.Val.con{+a, _}:
      Empty.absurd(K.Wp(Cd.Step.ret(v, fs), kd), w)

# Calls
# -----

# the def that a name finds is right
def Found(d: Maybe<&2, Cd.Def>, +kd: List<&2, Cd.Def>) -> Data:
  match d:
    case Some{x}:
      K.Df(x, kd)
    case None{}:
      Unit

def found(ds: List<&2, Cd.Def>, -kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, p: K.Dfs(ds, kd)) -> Found(Cd.Def.find(ds, k), kd):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      (pd, pr) = p
      By.bool(Sd.Name.is_eq(Cd.Def.name(d), k), hit => Found(Cd.Def.find.if(hit, d, u => Cd.Def.find(rest, k)), kd), pd, found(rest, kd, k, pr))

def call.wp(d: Maybe<&2, Cd.Def>, +vs: Cd.Val, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, p: Found(d, kd), w: K.Wf(vs, kd, K.Shape.one{K.Sort.list{}}), h: K.Fr(fs, kd, K.Sort.term{})) ->
  K.Wp(Cd.Step.call(d, vs, fs), kd):
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      ([K.Sort.list{}], K.Sort.term{}, (w, Unit{}), p, h)
    case Some{Cd.Def.run{_, _}}:
      Unit{}
    case None{}:
      Unit{}

def jump.wp(d: Maybe<&2, Cd.Def>, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, p: Found(d, kd), h: K.Fr(fs, kd, K.Sort.term{})) -> K.Wp(Cd.Step.jump(d, fs), kd):
  match d:
    case Some{Cd.Def.run{_, _}}:
      ([K.Sort.list{}], K.Sort.term{}, (Unit{}, Unit{}), p, h)
    case Some{Cd.Def.fun{_, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def if.wp(ok: Bool, -s: Cd.State, -kd: List<&2, Cd.Def>, h: K.Ws(s, kd)) -> K.Wp(Cd.Step.if(ok, s), kd):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

# a function on a term
def app.wp(+kd: List<&2, Cd.Def>, +d: Bool, f: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>, p: K.Dfs(kd, kd),
  wf: K.Wf(f, kd, K.Shape.one{K.Sort.term{}}), wx: K.Wf(x, kd, K.Shape.one{K.Sort.term{}}), h: K.Fr(fs, kd, K.Sort.term{})) -> K.Wp(Cd.Step.app(kd, d, f, x, fs), kd):
  match f:
    case Cd.Val.fun{d2, +g, +vs}:
      (+ks, wv, kg) = wf
      if.wp(Cd.Bool.is_eq(d, d2), Cd.State{g, Cd.Val.snoc(vs, x), fs}, kd, (K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.term{}, V.snoc.wf(vs, x, kd, ks, K.Sort.term{}, wv, wx), kg, h))
    case Cd.Val.pap{+k, d2, +vs}:
      By.bool(Cd.Bool.is_eq(d, d2), ok => K.Wp(Cd.Step.app.pap(ok, kd, k, vs, d, x, fs), kd), (+ys = {Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}} : Cd.Val}; call.wp(Cd.Def.find(kd, k), Cd.Val.append(vs, ys), fs, kd, found(kd, kd, k, p), V.list.wf(vs, ys, kd, wf, (Unit{}, wx, Unit{})), h)), Unit{})
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def apply.if(+kd: List<&2, Cd.Def>, dead: Bool, t: Bool, f: Cd.Val, +x: Cd.Val, fs: List<&2, Cd.Frame>, p: K.Dfs(kd, kd),
  wf: K.Wf(f, kd, K.Shape.one{K.Sort.term{}}), wx: K.Wf(x, kd, K.Shape.one{K.Sort.term{}}), h: K.Fr(fs, kd, K.Sort.term{})) -> K.Wp(Cd.Step.apply.if(kd, dead, t, f, x, fs), kd):
  match dead t:
    case True{} _:
      app.wp(kd, dead, f, x, fs, p, wf, wx, h)
    case False{} False{}:
      app.wp(kd, dead, f, x, fs, p, wf, wx, h)
    case False{} True{}:
      ([K.Sort.term{}], K.Sort.term{}, (wx, Unit{}), ({==}, {==}), ([K.Sort.term{}], K.Sort.term{}, (wf, Unit{}), ({==}, {==}, {==}), h))

# a function on the list xs of its arguments
def apply.wp(+kd: List<&2, Cd.Def>, +t: Bool, +f: Cd.Val, xs: Cd.Val, +fs: List<&2, Cd.Frame>, p: K.Dfs(kd, kd),
  wf: K.Wf(f, kd, K.Shape.one{K.Sort.term{}}), w: K.Wf(xs, kd, K.Shape.one{K.Sort.list{}}), h: K.Fr(fs, kd, K.Sort.term{})) -> K.Wp(Cd.Step.apply(kd, t, f, xs, fs), kd):
  match xs:
    case Cd.Val.nil{}:
      ret.wp(f, fs, kd, K.Sort.term{}, wf, h)
    case Cd.Val.con{a, b}:
      match a:
        case Cd.Val.lab{+q}:
          match b:
            case Cd.Val.con{+x, +more}:
              (_, wx, wr) = w
              apply.if(kd, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, Cd.Step.apply.rest(t, more, fs), p, wf, wx, {\{Cd.Val.con: _ => _ => w2 => ([K.Sort.list{}], K.Sort.term{}, (w2, Unit{}), ({==}, {==}, {==}), h); \{Cd.Val.nil: w2 => h; \{Cd.Val.lab: _ => w2 => h; \{Cd.Val.rfl: w2 => h; \{Cd.Val.opq: w2 => h; \{Cd.Val.tup: _ => _ => _ => w2 => h; \{Cd.Val.fun: _ => _ => _ => w2 => h; \{Cd.Val.exp: _ => _ => w2 => h; \{Cd.Val.pap: _ => _ => _ => w2 => h; \{}}}}}}}}}} : @xs2: Cd.Val -> @w2: K.Wf(xs2, kd, K.Shape.one{K.Sort.list{}}) -> K.Fr(Cd.Step.apply.rest(t, xs2, fs), kd, K.Sort.term{})}(more, wr))
            case Cd.Val.lab{_}:
              Unit{}
            case Cd.Val.rfl{}:
              Unit{}
            case Cd.Val.opq{}:
              Unit{}
            case Cd.Val.tup{_, _, _}:
              Unit{}
            case Cd.Val.fun{_, _, _}:
              Unit{}
            case Cd.Val.exp{_, _}:
              Unit{}
            case Cd.Val.pap{_, _, _}:
              Unit{}
            case Cd.Val.nil{}:
              Unit{}
        case Cd.Val.rfl{}:
          Unit{}
        case Cd.Val.opq{}:
          Unit{}
        case Cd.Val.tup{_, _, _}:
          Unit{}
        case Cd.Val.fun{_, _, _}:
          Unit{}
        case Cd.Val.exp{_, _}:
          Unit{}
        case Cd.Val.pap{_, _, _}:
          Unit{}
        case Cd.Val.nil{}:
          Unit{}
        case Cd.Val.con{_, _}:
          Unit{}
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}

# Parts of values
# ---------------

def more.wp(v: Cd.Val, +a: Cd.Code, +m: Cd.Code, +e: Cd.Val, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort,
  we: K.Wf(e, kd, K.Shape.env{ks}), ka: K.Kd(a, kd, ks, r), km: K.Kd(m, kd, ks, r), h: K.Fr(fs, kd, r)) -> K.Wp(Cd.Step.more(v, a, m, e, fs), kd):
  match v:
    case Cd.Val.con{_, _}:
      (ks, r, we, ka, h)
    case Cd.Val.nil{}:
      (ks, r, we, km, h)
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}

def open.wp(v: Cd.Val, +c: Cd.Code, +e: Cd.Val, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort,
  w: K.Wf(v, kd, K.Shape.one{K.Sort.list{}}), we: K.Wf(e, kd, K.Shape.env{ks}), kc: K.Kd(c, kd, K.Sorts.snoc(K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.list{}), r), h: K.Fr(fs, kd, r)) ->
  K.Wp(Cd.Step.open(v, c, e, fs), kd):
  match v:
    case Cd.Val.con{+a, +b}:
      (wa, wb) = w
      (K.Sorts.snoc(K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.list{}), r,
        V.snoc.wf(Cd.Val.snoc(e, a), b, kd, K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.list{}, V.snoc.wf(e, a, kd, ks, K.Sort.term{}, we, wa), wb), kc, h)
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}

def split.wp(+d: Bool, v: Cd.Val, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort,
  w: K.Wf(v, kd, K.Shape.one{K.Sort.term{}}), we: K.Wf(e, kd, K.Shape.env{ks}), kc: K.Kd(c, kd, K.Sorts.snoc(K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.term{}), r), h: K.Fr(fs, kd, r)) ->
  K.Wp(Cd.Step.split(d, v, c, e, fs), kd):
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      (wa, wb) = w
      if.wp(Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)), Cd.State{c, Cd.Val.snoc(Cd.Val.snoc(e, a), b), fs}, kd,
        (K.Sorts.snoc(K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.term{}), r,
          V.snoc.wf(Cd.Val.snoc(e, a), b, kd, K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.term{}, V.snoc.wf(e, a, kd, ks, K.Sort.term{}, we, wa), wb), kc, h))
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def unpair.wp(v: Cd.Val, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort,
  w: K.Wf(v, kd, K.Shape.one{K.Sort.term{}}), we: K.Wf(e, kd, K.Shape.env{ks}),
  kc: K.Kd(c, kd, K.Sorts.snoc(K.Sorts.snoc(K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.term{}), K.Sort.term{}), r), h: K.Fr(fs, kd, r)) ->
  K.Wp(Cd.Step.unpair(v, c, e, fs), kd):
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      (wa, wb) = w
      +l = {Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))} : Cd.Val}
      +k1 = K.Sorts.snoc(ks, K.Sort.term{})
      (K.Sorts.snoc(K.Sorts.snoc(k1, K.Sort.term{}), K.Sort.term{}), r,
        V.snoc.wf(Cd.Val.snoc(Cd.Val.snoc(e, l), a), b, kd, K.Sorts.snoc(k1, K.Sort.term{}), K.Sort.term{},
          V.snoc.wf(Cd.Val.snoc(e, l), a, kd, k1, K.Sort.term{}, V.snoc.wf(e, l, kd, ks, K.Sort.term{}, we, Unit{}), wa), wb), kc, h)
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def mat.wp(v: Cd.Val, +k: List<&2, Word(8n)>, +a: Cd.Code, +m: Cd.Code, +e: Cd.Val, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort,
  +we: K.Wf(e, kd, K.Shape.env{ks}), ka: K.Kd(a, kd, ks, r), km: K.Kd(m, kd, ks, r), +h: K.Fr(fs, kd, r)) -> K.Wp(Cd.Step.mat(v, k, a, m, e, fs), kd):
  match v:
    case Cd.Val.lab{+j}:
      By.bool(Sd.Name.is_eq(j, k), hit => K.Wp(Cd.Step.pick(hit, a, m, e, fs), kd), (ks, r, we, ka, h), (ks, r, we, km, h))
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def rfl.wp(v: Cd.Val, -s: Cd.State, -kd: List<&2, Cd.Def>, h: K.Ws(s, kd)) -> K.Wp(Cd.Step.rfl(v, s), kd):
  match v:
    case Cd.Val.rfl{}:
      h
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

# the label x of a live pair, whose second component is t
def case.lab(x: Cd.Val, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +a: Cd.Code, +m: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort,
  w: K.Wf(t, kd, K.Shape.one{K.Sort.term{}}), +we: K.Wf(e, kd, K.Shape.env{ks}), ka: K.Kd(a, kd, K.Sorts.append(ks, K.Sorts.terms(n)), r), km: K.Kd(m, kd, ks, r), +h: K.Fr(fs, kd, r)) ->
  K.Wp(Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, x, t}, k, n, a, m, e, fs), kd):
  match x:
    case Cd.Val.lab{+j}:
      By.bool(Sd.Name.is_eq(j, k), hit => K.Wp(Cd.Step.case.if(hit, Cd.Val.fields(n, t), a, m, e, fs), kd), By.maybe(Cd.Val, Cd.Val.fields(n, t), vs2 => @g2: V.Flds(vs2, kd, n) -> K.Wp(Cd.Step.case.hit(vs2, a, e, fs), kd), g2 => Unit{}, +xs => g2 => (K.Sorts.append(ks, K.Sorts.terms(n)), r, V.append.wf(e, xs, kd, ks, K.Sorts.terms(n), we, g2), ka, h))(V.flds(n, t, kd, w)), (ks, r, we, km, h))
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def case.live(x: Cd.Val, -t: Cd.Val, -k: List<&2, Word(8n)>, -n: Nat, -a: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  {Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, x, t}, k, n, a, m, e, fs) == Cd.Step.case(Cd.Val.tup{Bk.Quan.Q2{}, x, t}, k, n, a, m, e, fs) : Cd.Step}:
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

def case.wp(v: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, +a: Cd.Code, +m: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +r: K.Sort,
  w: K.Wf(v, kd, K.Shape.one{K.Sort.term{}}), we: K.Wf(e, kd, K.Shape.env{ks}), ka: K.Kd(a, kd, K.Sorts.append(ks, K.Sorts.terms(n)), r), km: K.Kd(m, kd, ks, r), h: K.Fr(fs, kd, r)) ->
  K.Wp(Cd.Step.case(v, k, n, a, m, e, fs), kd):
  match v:
    case Cd.Val.tup{Bk.Quan.Q0{}, +x, +t}:
      match x:
        case Cd.Val.lab{_}:
          Unit{}
        case Cd.Val.rfl{}:
          Unit{}
        case Cd.Val.opq{}:
          Unit{}
        case Cd.Val.tup{_, _, _}:
          Unit{}
        case Cd.Val.fun{_, _, _}:
          Unit{}
        case Cd.Val.exp{_, _}:
          Unit{}
        case Cd.Val.pap{_, _, _}:
          Unit{}
        case Cd.Val.nil{}:
          Unit{}
        case Cd.Val.con{_, _}:
          Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, +x, +t}:
      (_, wt) = w
      case.lab(x, t, k, n, a, m, e, fs, kd, ks, r, wt, we, ka, km, h)
    case Cd.Val.tup{Bk.Quan.Q2{}, +x, +t}:
      (_, wt) = w
      %case.live(x, t, k, n, a, m, e, fs) : K.Wp(_, kd)
      case.lab(x, t, k, n, a, m, e, fs, kd, ks, r, wt, we, ka, km, h)
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def min.wp(a: Cd.Val, b: Cd.Val, fs: List<&2, Cd.Frame>, -kd: List<&2, Cd.Def>, h: K.Fr(fs, kd, K.Sort.term{})) -> K.Wp(Cd.Step.min(a, b, fs), kd):
  match a:
    case Cd.Val.lab{+i}:
      match b:
        case Cd.Val.lab{+j}:
          {\{Some: \{Bk.Term.Lab: +k => ret.wp(Cd.Val.lab{k}, fs, kd, K.Sort.term{}, Unit{}, h); \{Bk.Term.Var: _ => Unit{}; \{Bk.Term.Ref: _ => Unit{}; \{Bk.Term.Ann: _ => _ => Unit{}; \{Bk.Term.Let: _ => _ => _ => Unit{}; \{Bk.Term.Typ: _ => Unit{}; \{Bk.Term.Min: _ => _ => Unit{}; \{Bk.Term.All: _ => _ => _ => Unit{}; \{Bk.Term.Lam: _ => _ => Unit{}; \{Bk.Term.App: _ => _ => _ => Unit{}; \{Bk.Term.Sig: _ => _ => _ => Unit{}; \{Bk.Term.Tup: _ => _ => _ => Unit{}; \{Bk.Term.Prj: _ => Unit{}; \{Bk.Term.Enu: _ => Unit{}; \{Bk.Term.Mat: _ => _ => _ => Unit{}; \{Bk.Term.Efq: Unit{}; \{Bk.Term.Eql: _ => _ => _ => Unit{}; \{Bk.Term.Rfl: Unit{}; \{Bk.Term.Rwt: _ => _ => _ => Unit{}; \{}}}}}}}}}}}}}}}}}}}}; \{None: Unit{}; \{}}} : @m2: Maybe<Bk.Term> -> K.Wp(Cd.Step.min.of(m2, fs), kd)}(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}))
        case Cd.Val.rfl{}:
          Unit{}
        case Cd.Val.opq{}:
          Unit{}
        case Cd.Val.tup{_, _, _}:
          Unit{}
        case Cd.Val.fun{_, _, _}:
          Unit{}
        case Cd.Val.exp{_, _}:
          Unit{}
        case Cd.Val.pap{_, _, _}:
          Unit{}
        case Cd.Val.nil{}:
          Unit{}
        case Cd.Val.con{_, _}:
          Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}
