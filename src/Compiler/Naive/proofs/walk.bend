# Naive: the walk of a case tree, with the node where it ends
# ===========================================================
#
# WP is Eval.walk, but it says where the walk stands: so a walk that waits can
# go on with more arguments.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El

def P2(A: Type) -> Type:
  Sigma<A, _ => A>

def Eq2(-A: Type, p: P2(A)) -> Type:
  match p:
    case Tuple{x, y}:
      {x == y : A}

type WR is Data:
  # a term that is no node, with its environment and the arguments left
  WR.leaf{u: Bk.Term, e: List<&2, Bk.Term>, xs: List<&2, El.Arg>}
  # a node with no argument left
  WR.waits{u: Bk.Term, e: List<&2, Bk.Term>}
  WR.none{}

def WP.if(b: Bool, r: WR) -> WR:
  match b:
    case True{}:
      r
    case False{}:
      WR.none{}

def WP.pick(b: Bool, r: WR, s: WR) -> WR:
  match b:
    case True{}:
      r
    case False{}:
      s

def WP.app(node: Bool, r: WR, u: Bk.Term, e: List<&2, Bk.Term>, ys: List<&2, El.Arg>) -> WR:
  match node:
    case True{}:
      r
    case False{}:
      WR.leaf{u, e, ys}

def WP.end(node: Bool, u: Bk.Term, e: List<&2, Bk.Term>, ys: List<&2, El.Arg>) -> WR:
  match node:
    case True{}:
      match ys:
        case Nil{}:
          WR.waits{u, e}
        case _:
          WR.none{}
    case False{}:
      WR.leaf{u, e, ys}

def WP(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) -> WR:
  match t xs:
    case Bk.Term.Lam{p, f} Con{El.Arg{q, x}, rest}:
      WP.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest))
    case Bk.Term.Prj{h} Con{El.Arg{q, Bk.Term.Tup{r, a, b}}, rest}:
      WP.if(El.Quan.live(q), WP(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}))
    case Bk.Term.Mat{k, h, m} Con{El.Arg{q, Bk.Term.Lab{j}}, rest}:
      WP.if(El.Quan.live(q), WP.pick(Sd.Name.is_eq(j, k), WP(h, e, rest), WP(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})))
    case Bk.Term.App{q, f, Bk.Term.Var{v}} ys:
      WP.app(El.Term.takes(El.Term.head(f)), WP(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys)
    case u ys:
      WP.end(El.Term.takes(u), u, e, ys)

# Eval's walk
# -----------

def ev(w: WR) -> Maybe<Maybe<Bk.Term>>:
  match w:
    case WR.leaf{u, e, xs}:
      Some{Some{El.Term.spine(xs, El.Term.subst(u, e, 0n))}}
    case WR.waits{_, _}:
      Some{None{}}
    case WR.none{}:
      None{}

def ev.if(b: Bool, r: WR) -> {El.Eval.walk.if(b, ev(r)) == ev(WP.if(b, r)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ev.pick(b: Bool, r: WR, s: WR) -> {El.Eval.walk.pick(b, ev(r), ev(s)) == ev(WP.pick(b, r, s)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ev.app(b: Bool, r: WR, -u: Bk.Term, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>) ->
  {El.Eval.walk.app(b, ev(r), El.Term.spine(ys, El.Term.subst(u, e, 0n))) == ev(WP.app(b, r, u, e, ys)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ev.end(b: Bool, +u: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>) ->
  {El.Eval.walk.leaf(b, xs, El.Term.spine(xs, El.Term.subst(u, e, 0n))) == ev(WP.end(b, u, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  match b xs:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      {==}
    case False{} _:
      {==}

def EvP(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) -> P2(Maybe<Maybe<Bk.Term>>):
  Tuple{El.Eval.walk(u, e, xs), ev(WP(u, e, xs))}

def EvD(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) -> P2(Maybe<Maybe<Bk.Term>>):
  Tuple{El.Eval.walk.leaf(El.Term.takes(u), xs, El.Term.spine(xs, El.Term.subst(u, e, 0n))), ev(WP.end(El.Term.takes(u), u, e, xs))}

def EvG(u: Bk.Term, f0: @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> P2(Maybe<Maybe<Bk.Term>>)) -> Type:
  @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> Eq2(Maybe<Maybe<Bk.Term>>, f0(e, xs))

def ev.lam(+p: Bk.Quan, +f: Bk.Term, ih: EvG(f, +e => +xs => EvP(f, e, xs)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>) ->
  {El.Eval.walk(Bk.Term.Lam{p, f}, e, xs) == ev(WP(Bk.Term.Lam{p, f}, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(f, Con{x, e}, rest), ev(WP(f, Con{x, e}, rest)), ih(Con{x, e}, rest)) :
        {El.Eval.walk.if(El.Quan.binds(p, q, x), _) == ev(WP.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest))) : Maybe<Maybe<Bk.Term>>}
      ev.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest))

def ev.prj(+h: Bk.Term, ih: EvG(h, +e => +xs => EvP(h, e, xs)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>) ->
  {El.Eval.walk(Bk.Term.Prj{h}, e, xs) == ev(WP(Bk.Term.Prj{h}, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      Vt.term.at.f(10n, P2(Maybe<Maybe<Bk.Term>>), x,
        u => EvP(Bk.Term.Prj{h}, e, Con{El.Arg{q, u}, rest}),
        _ => Tuple{None{}, None{}}, _ => p => Eq2(Maybe<Maybe<Bk.Term>>, p), _ => {==}, {==},
        +r => +a => +b =>
          (+ys = {Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}} : List<&2, El.Arg>};
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(h, e, ys), ev(WP(h, e, ys)), ih(e, ys)) :
            {El.Eval.walk.if(El.Quan.live(q), _) == ev(WP.if(El.Quan.live(q), WP(h, e, ys))) : Maybe<Maybe<Bk.Term>>};
          ev.if(El.Quan.live(q), WP(h, e, ys))))

def ev.mat(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, ihh: EvG(h, +e => +xs => EvP(h, e, xs)), ihm: EvG(m, +e => +xs => EvP(m, e, xs)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>) ->
  {El.Eval.walk(Bk.Term.Mat{k, h, m}, e, xs) == ev(WP(Bk.Term.Mat{k, h, m}, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      Vt.term.at.f(13n, P2(Maybe<Maybe<Bk.Term>>), x,
        u => EvP(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, u}, rest}),
        _ => Tuple{None{}, None{}}, _ => p => Eq2(Maybe<Maybe<Bk.Term>>, p), _ => {==}, {==},
        +j =>
          (+ys = {Con{El.Arg{q, Bk.Term.Lab{j}}, rest} : List<&2, El.Arg>};
          +b = Sd.Name.is_eq(j, k);
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(h, e, rest), ev(WP(h, e, rest)), ihh(e, rest)) :
            {El.Eval.walk.if(El.Quan.live(q), El.Eval.walk.pick(b, _, El.Eval.walk(m, e, ys))) == ev(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, ys)))) : Maybe<Maybe<Bk.Term>>};
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(m, e, ys), ev(WP(m, e, ys)), ihm(e, ys)) :
            {El.Eval.walk.if(El.Quan.live(q), El.Eval.walk.pick(b, ev(WP(h, e, rest)), _)) == ev(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, ys)))) : Maybe<Maybe<Bk.Term>>};
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk.pick(b, ev(WP(h, e, rest)), ev(WP(m, e, ys))), ev(WP.pick(b, WP(h, e, rest), WP(m, e, ys))), ev.pick(b, WP(h, e, rest), WP(m, e, ys))) :
            {El.Eval.walk.if(El.Quan.live(q), _) == ev(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, ys)))) : Maybe<Maybe<Bk.Term>>};
          ev.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, ys)))))

def ev.c_app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, ih: EvG(f, +e => +xs => EvP(f, e, xs)), +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) ->
  {El.Eval.walk(Bk.Term.App{q, f, x}, e, xs) == ev(WP(Bk.Term.App{q, f, x}, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  Vt.term.at.f(0n, P2(Maybe<Maybe<Bk.Term>>), x,
    u => EvP(Bk.Term.App{q, f, u}, e, xs),
    u => EvD(Bk.Term.App{q, f, u}, e, xs), _ => p => Eq2(Maybe<Maybe<Bk.Term>>, p),
    +u => ev.end(False{}, Bk.Term.App{q, f, u}, e, xs), {==},
    +v =>
      (+ys = {Con{El.Arg{q, El.Env.sub(e, v)}, xs} : List<&2, El.Arg>};
      +u = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term};
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(f, e, ys), ev(WP(f, e, ys)), ih(e, ys)) :
        {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), _, El.Term.spine(xs, El.Term.subst(u, e, 0n))) == ev(WP.app(El.Term.takes(El.Term.head(f)), WP(f, e, ys), u, e, xs)) : Maybe<Maybe<Bk.Term>>};
      ev.app(El.Term.takes(El.Term.head(f)), WP(f, e, ys), u, e, xs)))

def wp.eval(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) -> {El.Eval.walk(t, e, xs) == ev(WP(t, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  Vt.term.walk_ind(
    ~(@+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> P2(Maybe<Maybe<Bk.Term>>)),
    ~(u => +e0 => +xs0 => EvP(u, e0, xs0)),
    ~(u => +e0 => +xs0 => EvD(u, e0, xs0)),
    ~EvG,
    ~(+u => +e0 => +xs0 => ev.end(El.Term.takes(u), u, e0, xs0)),
    ~{==},
    ~(+p => +f => ih => +e0 => +xs0 => ev.lam(p, f, ih, e0, xs0)),
    ~ev.c_app,
    ~(+h => ih => +e0 => +xs0 => ev.prj(h, ih, e0, xs0)),
    ~(+k => +h => +m => ihh => ihm => +e0 => +xs0 => ev.mat(k, h, m, ihh, ihm, e0, xs0)),
    ~(+e0 => +xs0 => ev.end(True{}, Bk.Term.Efq{}, e0, xs0)),
    t)(e, xs)

# More arguments
# --------------

def app(xs: List<&2, El.Arg>, ys: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Con{x, app(rest, ys)}

# the walk that ends in w, with ys after its arguments
def cont(w: WR, ys: List<&2, El.Arg>) -> WR:
  match w:
    case WR.leaf{u, e, xs}:
      WR.leaf{u, e, app(xs, ys)}
    case WR.waits{u, e}:
      WP(u, e, ys)
    case WR.none{}:
      WR.none{}

def cont.if(b: Bool, r: WR, -ys: List<&2, El.Arg>) -> {WP.if(b, cont(r, ys)) == cont(WP.if(b, r), ys) : WR}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cont.pick(b: Bool, r: WR, s: WR, -ys: List<&2, El.Arg>) -> {WP.pick(b, cont(r, ys), cont(s, ys)) == cont(WP.pick(b, r, s), ys) : WR}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cont.app(b: Bool, r: WR, -u: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, El.Arg>, -ys: List<&2, El.Arg>) ->
  {WP.app(b, cont(r, ys), u, e, app(xs, ys)) == cont(WP.app(b, r, u, e, xs), ys) : WR}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cont.efq(xs: List<&2, El.Arg>, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>) ->
  {WP(Bk.Term.Efq{}, e, app(xs, ys)) == cont(WP(Bk.Term.Efq{}, e, xs), ys) : WR}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def ApP(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) -> P2(WR):
  Tuple{WP(u, e, app(xs, ys)), cont(WP(u, e, xs), ys)}

def ApD(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) -> P2(WR):
  Tuple{WP.end(False{}, u, e, app(xs, ys)), cont(WP.end(False{}, u, e, xs), ys)}

def ApG(u: Bk.Term, f0: @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> @+ys: List<&2, El.Arg> -> P2(WR)) -> Type:
  @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> @+ys: List<&2, El.Arg> -> Eq2(WR, f0(e, xs, ys))

def ap.end(+u: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {WP.end(False{}, u, e, app(xs, ys)) == cont(WP.end(False{}, u, e, xs), ys) : WR}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def ap.lam(+p: Bk.Quan, +f: Bk.Term, ih: ApG(f, +e => +xs => +ys => ApP(f, e, xs, ys)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {WP(Bk.Term.Lam{p, f}, e, app(xs, ys)) == cont(WP(Bk.Term.Lam{p, f}, e, xs), ys) : WR}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      %Equal.sym(WR, WP(f, Con{x, e}, app(rest, ys)), cont(WP(f, Con{x, e}, rest), ys), ih(Con{x, e}, rest, ys)) :
        {WP.if(El.Quan.binds(p, q, x), _) == cont(WP.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest)), ys) : WR}
      cont.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest), ys)

def ap.prj(+h: Bk.Term, ih: ApG(h, +e => +xs => +ys => ApP(h, e, xs, ys)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {WP(Bk.Term.Prj{h}, e, app(xs, ys)) == cont(WP(Bk.Term.Prj{h}, e, xs), ys) : WR}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      Vt.term.at.f(10n, P2(WR), x,
        u => ApP(Bk.Term.Prj{h}, e, Con{El.Arg{q, u}, rest}, ys),
        _ => Tuple{WR.none{}, WR.none{}}, _ => p => Eq2(WR, p), _ => {==}, {==},
        +r => +a => +b =>
          (+zs = {Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}} : List<&2, El.Arg>};
          %Equal.sym(WR, WP(h, e, app(zs, ys)), cont(WP(h, e, zs), ys), ih(e, zs, ys)) :
            {WP.if(El.Quan.live(q), _) == cont(WP.if(El.Quan.live(q), WP(h, e, zs)), ys) : WR};
          cont.if(El.Quan.live(q), WP(h, e, zs), ys)))

def ap.mat(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, ihh: ApG(h, +e => +xs => +ys => ApP(h, e, xs, ys)), ihm: ApG(m, +e => +xs => +ys => ApP(m, e, xs, ys)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {WP(Bk.Term.Mat{k, h, m}, e, app(xs, ys)) == cont(WP(Bk.Term.Mat{k, h, m}, e, xs), ys) : WR}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      Vt.term.at.f(13n, P2(WR), x,
        u => ApP(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, u}, rest}, ys),
        _ => Tuple{WR.none{}, WR.none{}}, _ => p => Eq2(WR, p), _ => {==}, {==},
        +j =>
          (+zs = {Con{El.Arg{q, Bk.Term.Lab{j}}, rest} : List<&2, El.Arg>};
          +b = Sd.Name.is_eq(j, k);
          %Equal.sym(WR, WP(h, e, app(rest, ys)), cont(WP(h, e, rest), ys), ihh(e, rest, ys)) :
            {WP.if(El.Quan.live(q), WP.pick(b, _, WP(m, e, app(zs, ys)))) == cont(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, zs))), ys) : WR};
          %Equal.sym(WR, WP(m, e, app(zs, ys)), cont(WP(m, e, zs), ys), ihm(e, zs, ys)) :
            {WP.if(El.Quan.live(q), WP.pick(b, cont(WP(h, e, rest), ys), _)) == cont(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, zs))), ys) : WR};
          %Equal.sym(WR, WP.pick(b, cont(WP(h, e, rest), ys), cont(WP(m, e, zs), ys)), cont(WP.pick(b, WP(h, e, rest), WP(m, e, zs)), ys), cont.pick(b, WP(h, e, rest), WP(m, e, zs), ys)) :
            {WP.if(El.Quan.live(q), _) == cont(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, zs))), ys) : WR};
          cont.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, zs)), ys)))

def ap.c_app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, ih: ApG(f, +e => +xs => +ys => ApP(f, e, xs, ys)), +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {WP(Bk.Term.App{q, f, x}, e, app(xs, ys)) == cont(WP(Bk.Term.App{q, f, x}, e, xs), ys) : WR}:
  Vt.term.at.f(0n, P2(WR), x,
    u => ApP(Bk.Term.App{q, f, u}, e, xs, ys),
    u => ApD(Bk.Term.App{q, f, u}, e, xs, ys), _ => p => Eq2(WR, p),
    +u => ap.end(Bk.Term.App{q, f, u}, e, xs, ys), {==},
    +v =>
      (+zs = {Con{El.Arg{q, El.Env.sub(e, v)}, xs} : List<&2, El.Arg>};
      +u = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term};
      %Equal.sym(WR, WP(f, e, app(zs, ys)), cont(WP(f, e, zs), ys), ih(e, zs, ys)) :
        {WP.app(El.Term.takes(El.Term.head(f)), _, u, e, app(xs, ys)) == cont(WP.app(El.Term.takes(El.Term.head(f)), WP(f, e, zs), u, e, xs), ys) : WR};
      cont.app(El.Term.takes(El.Term.head(f)), WP(f, e, zs), u, e, xs, ys)))

def wp.app(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) -> {WP(t, e, app(xs, ys)) == cont(WP(t, e, xs), ys) : WR}:
  Vt.term.walk_ind(
    ~(@+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> @+ys0: List<&2, El.Arg> -> P2(WR)),
    ~(u => +e0 => +xs0 => +ys0 => ApP(u, e0, xs0, ys0)),
    ~(u => +e0 => +xs0 => +ys0 => ApD(u, e0, xs0, ys0)),
    ~ApG,
    ~(+u => +e0 => +xs0 => +ys0 => ap.end(u, e0, xs0, ys0)),
    ~{==},
    ~(+p => +f => ih => +e0 => +xs0 => +ys0 => ap.lam(p, f, ih, e0, xs0, ys0)),
    ~ap.c_app,
    ~(+h => ih => +e0 => +xs0 => +ys0 => ap.prj(h, ih, e0, xs0, ys0)),
    ~(+k => +h => +m => ihh => ihm => +e0 => +xs0 => +ys0 => ap.mat(k, h, m, ihh, ihm, e0, xs0, ys0)),
    ~(+e0 => +xs0 => +ys0 => cont.efq(xs0, e0, ys0)),
    t)(e, xs, ys)
