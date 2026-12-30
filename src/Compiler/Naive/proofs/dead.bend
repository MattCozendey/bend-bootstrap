# Naive: the node where the walk of a def with no argument waits
# ==============================================================
#
# The body of a function is this node, or it is a call of a case tree with
# variables that no binder has. No Prj and no Mat looks into such a variable, so
# the walk goes only through Lams, and Term.dead_at finds the node.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../impl.bend as Nv
import ./kit.bend as K
import ./walk.bend as W
import ./arity.bend as Ar
import ./ghost2.bend as G2
import ./evn.bend as Ev

# t is no pair and no label
def nd(+t: Bk.Term) -> Bool:
  Bool.and(Bool.not(G2.isT(t)), Bool.not(G2.isL(t)))

def nds(e: List<&2, Bk.Term>) -> Bool:
  match e:
    case Nil{}: True{}
    case Con{+x, rest}: Bool.and(nd(x), nds(rest))

def ndx(xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{El.Arg{_, +x}, rest}: Bool.and(nd(x), ndx(rest))

def nd.t(+x: Bk.Term, h: {nd(x) == True{} : Bool}) -> {G2.isT(x) == False{} : Bool}:
  Kt.not.t(G2.isT(x), K.and.l(Bool.not(G2.isT(x)), Bool.not(G2.isL(x)), h))

def nd.l(+x: Bk.Term, h: {nd(x) == True{} : Bool}) -> {G2.isL(x) == False{} : Bool}:
  Kt.not.t(G2.isL(x), K.and.r(Bool.not(G2.isT(x)), Bool.not(G2.isL(x)), h))

def nd.sub(e: List<&2, Bk.Term>, i: Nat, h: {nds(e) == True{} : Bool}) -> {nd(El.Env.sub(e, i)) == True{} : Bool}:
  match e i:
    case Nil{} _: {==}
    case Con{+x, +rest} 0n: K.and.l(nd(x), nds(rest), h)
    case Con{+x, +rest} 1n+j: nd.sub(rest, j, K.and.r(nd(x), nds(rest), h))

# v is a node, and u finds the deadness of its argument after xs
def WN(+u: Bk.Term, xs: List<&2, El.Arg>, +v: Bk.Term) -> Data:
  K.P2({El.Term.takes(v) == True{} : Bool}, {Nv.Term.dead_at(u, Ar.alen(xs)) == Nv.Term.dead_at(v, 0n) : Bool})

def leaf.no(-X: Type, -u: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, El.Arg>, -v: Bk.Term, -e2: List<&2, Bk.Term>, h: {W.WR.leaf{u, e, xs} == W.WR.waits{v, e2} : W.WR}) -> X:
  K.ff(X, Equal.cong(W.WR, Bool, w => Ar.is_wait(w), W.WR.leaf{u, e, xs}, W.WR.waits{v, e2}, h))

def none.no(-X: Type, -v: Bk.Term, -e2: List<&2, Bk.Term>, -w: W.WR, n: {w == W.WR.none{} : W.WR}, h: {w == W.WR.waits{v, e2} : W.WR}) -> X:
  K.ff(X, Equal.cong(W.WR, Bool, z => Ar.is_wait(z), W.WR.none{}, W.WR.waits{v, e2}, Equal.trans(W.WR, W.WR.none{}, w, W.WR.waits{v, e2}, Equal.sym(W.WR, w, W.WR.none{}, n), h)))

def node.of(w: W.WR) -> Bk.Term:
  match w:
    case W.WR.waits{u, _}: u
    case _: Bk.Term.Efq{}

# the walk waits at once
def wn.nil(+u: Bk.Term, -e: List<&2, Bk.Term>, +v: Bk.Term, -e2: List<&2, Bk.Term>, hu: {El.Term.takes(u) == True{} : Bool}, h: {W.WR.waits{u, e} == W.WR.waits{v, e2} : W.WR}) -> WN(u, Nil{}, v):
  %Equal.cong(W.WR, Bk.Term, w => node.of(w), W.WR.waits{u, e}, W.WR.waits{v, e2}, h) : WN(u, Nil{}, _)
  (hu, {==})

def wn.lam(b: Bool, -f: Bk.Term, -rest: List<&2, El.Arg>, +v: Bk.Term, -e2: List<&2, Bk.Term>, -r: W.WR, h: {W.WP.if(b, r) == W.WR.waits{v, e2} : W.WR}, g: @hr: {r == W.WR.waits{v, e2} : W.WR} -> WN(f, rest, v)) -> WN(f, rest, v):
  match b:
    case True{}: g(h)
    case False{}: none.no(WN(f, rest, v), v, e2, W.WR.none{}, {==}, h)

def wn.app(b: Bool, -f: Bk.Term, -xs: List<&2, El.Arg>, +v: Bk.Term, -e2: List<&2, Bk.Term>, -r: W.WR, -u: Bk.Term, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>, h: {W.WP.app(b, r, u, e, ys) == W.WR.waits{v, e2} : W.WR}, g: @hr: {r == W.WR.waits{v, e2} : W.WR} -> WN(f, xs, v)) -> WN(f, xs, v):
  match b:
    case True{}: g(h)
    case False{}: leaf.no(WN(f, xs, v), u, e, ys, v, e2, h)

def wn.on(xs: List<&2, El.Arg>, +u: Bk.Term, +e: List<&2, Bk.Term>, +v: Bk.Term, -e2: List<&2, Bk.Term>, +hx: {ndx(xs) == True{} : Bool}, hu: {El.Term.takes(u) == True{} : Bool},
  hnil: {W.WP(u, e, Nil{}) == W.WR.waits{v, e2} : W.WR} -> WN(u, Nil{}, v),
  hcon: @+q: Bk.Quan -> @+x: Bk.Term -> @+rest: List<&2, El.Arg> -> @+hx0: {ndx(Con{El.Arg{q, x}, rest}) == True{} : Bool} -> {W.WP(u, e, Con{El.Arg{q, x}, rest}) == W.WR.waits{v, e2} : W.WR} -> WN(u, Con{El.Arg{q, x}, rest}, v),
  h: {W.WP(u, e, xs) == W.WR.waits{v, e2} : W.WR}) -> WN(u, xs, v):
  match xs:
    case Nil{}: hnil(h)
    case Con{El.Arg{+q, +x}, +rest}: hcon(q, x, rest, hx, h)

def WalkG(u: Bk.Term, w: @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> W.WR) -> Type:
  @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> @+v: Bk.Term -> @-e2: List<&2, Bk.Term> ->
      @+he: {nds(e) == True{} : Bool} -> @+hx: {ndx(xs) == True{} : Bool} -> {w(e, xs) == W.WR.waits{v, e2} : W.WR} -> WN(u, xs, v)

def wn.lambda(+p: Bk.Quan, +f: Bk.Term, ih: WalkG(f, W.WP(f))) ->
  WalkG(Bk.Term.Lam{p, f}, W.WP(Bk.Term.Lam{p, f})):
  +e => +xs => +v => e2 => +he => +hx => h0 =>
      wn.on(xs, Bk.Term.Lam{p, f}, e, v, e2, hx, {==}, g => wn.nil(Bk.Term.Lam{p, f}, e, v, e2, {==}, g),
        +q => +x => +rest => +hx0 => g => wn.lam(El.Quan.binds(p, q, x), f, rest, v, e2, W.WP(f, Con{x, e}, rest), g, hr => ih(Con{x, e}, rest, v, e2, K.and.i(nd(x), nds(e), K.and.l(nd(x), ndx(rest), hx0), he), K.and.r(nd(x), ndx(rest), hx0), hr)), h0)

def wn.apply(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, ih: WalkG(f, W.WP(f))) ->
  WalkG(Bk.Term.App{q, f, x}, W.WP(Bk.Term.App{q, f, x})):
  +e => +xs => +v => e2 => +he => +hx =>
      Vt.term.at.f(0n, W.WR, x, x0 => W.WP(Bk.Term.App{q, f, x0}, e, xs), x0 => W.WR.leaf{Bk.Term.App{q, f, x0}, e, xs}, x0 => r => @h0: {r == W.WR.waits{v, e2} : W.WR} -> WN(Bk.Term.App{q, f, x0}, xs, v),
        +x0 => h0 => leaf.no(WN(Bk.Term.App{q, f, x0}, xs, v), Bk.Term.App{q, f, x0}, e, xs, v, e2, h0), {==},
        +i => h0 => wn.app(El.Term.takes(El.Term.head(f)), f, Con{El.Arg{q, El.Env.sub(e, i)}, xs}, v, e2, W.WP(f, e, Con{El.Arg{q, El.Env.sub(e, i)}, xs}), Bk.Term.App{q, f, Bk.Term.Var{i}}, e, xs, h0,
          g => ih(e, Con{El.Arg{q, El.Env.sub(e, i)}, xs}, v, e2, he, K.and.i(nd(El.Env.sub(e, i)), ndx(xs), nd.sub(e, i, he), hx), g)))

def wn.leaf(-u: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, El.Arg>, -v: Bk.Term, -e2: List<&2, Bk.Term>, h: {W.WR.leaf{u, e, xs} == W.WR.waits{v, e2} : W.WR}) -> WN(u, xs, v):
  leaf.no(WN(u, xs, v), u, e, xs, v, e2, h)

def wn(u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +v: Bk.Term, -e2: List<&2, Bk.Term>, +he: {nds(e) == True{} : Bool}, +hx: {ndx(xs) == True{} : Bool}, h: {W.WP(u, e, xs) == W.WR.waits{v, e2} : W.WR}) -> WN(u, xs, v):
  match u:
    case Bk.Term.Lam{+p, +f}:
      wn.lambda(p, f, wn(f), e, xs, v, e2, he, hx, h)
    case Bk.Term.App{+q, +f, +x}:
      wn.apply(q, f, x, wn(f), e, xs, v, e2, he, hx, h)
    case Bk.Term.Prj{+f}:
      wn.on(xs, Bk.Term.Prj{f}, e, v, e2, hx, {==}, g => wn.nil(Bk.Term.Prj{f}, e, v, e2, {==}, g),
        +q => +x => +rest => +hx0 => g => none.no(WN(Bk.Term.Prj{f}, Con{El.Arg{q, x}, rest}, v), v, e2, W.WP(Bk.Term.Prj{f}, e, Con{El.Arg{q, x}, rest}), Ev.prj.wn(x, f, e, q, rest, Bo.and.f.r(El.Quan.live(q), G2.isT(x), nd.t(x, K.and.l(nd(x), ndx(rest), hx0)))), g), h)
    case Bk.Term.Mat{+k, +a, +m}:
      wn.on(xs, Bk.Term.Mat{k, a, m}, e, v, e2, hx, {==}, g => wn.nil(Bk.Term.Mat{k, a, m}, e, v, e2, {==}, g),
        +q => +x => +rest => +hx0 => g => none.no(WN(Bk.Term.Mat{k, a, m}, Con{El.Arg{q, x}, rest}, v), v, e2, W.WP(Bk.Term.Mat{k, a, m}, e, Con{El.Arg{q, x}, rest}), Ev.mat.wn(x, k, a, m, e, q, rest, Bo.and.f.r(El.Quan.live(q), G2.isL(x), nd.l(x, K.and.l(nd(x), ndx(rest), hx0)))), g), h)
    case Bk.Term.Efq{}:
      wn.on(xs, Bk.Term.Efq{}, e, v, e2, hx, {==}, g => wn.nil(Bk.Term.Efq{}, e, v, e2, {==}, g),
        +q => +x => +rest => _ => g => none.no(WN(Bk.Term.Efq{}, Con{El.Arg{q, x}, rest}, v), v, e2, W.WR.none{}, {==}, g), h)
    case Bk.Term.Var{i}: wn.leaf(Bk.Term.Var{i}, e, xs, v, e2, h)
    case Bk.Term.Ref{k}: wn.leaf(Bk.Term.Ref{k}, e, xs, v, e2, h)
    case Bk.Term.Ann{x, T}: wn.leaf(Bk.Term.Ann{x, T}, e, xs, v, e2, h)
    case Bk.Term.Let{q, y, f}: wn.leaf(Bk.Term.Let{q, y, f}, e, xs, v, e2, h)
    case Bk.Term.Typ{q}: wn.leaf(Bk.Term.Typ{q}, e, xs, v, e2, h)
    case Bk.Term.Min{a, b}: wn.leaf(Bk.Term.Min{a, b}, e, xs, v, e2, h)
    case Bk.Term.All{q, A, B}: wn.leaf(Bk.Term.All{q, A, B}, e, xs, v, e2, h)
    case Bk.Term.Sig{q, A, B}: wn.leaf(Bk.Term.Sig{q, A, B}, e, xs, v, e2, h)
    case Bk.Term.Tup{q, a, b}: wn.leaf(Bk.Term.Tup{q, a, b}, e, xs, v, e2, h)
    case Bk.Term.Enu{ks}: wn.leaf(Bk.Term.Enu{ks}, e, xs, v, e2, h)
    case Bk.Term.Lab{k}: wn.leaf(Bk.Term.Lab{k}, e, xs, v, e2, h)
    case Bk.Term.Eql{a, b, T}: wn.leaf(Bk.Term.Eql{a, b, T}, e, xs, v, e2, h)
    case Bk.Term.Rfl{}: wn.leaf(Bk.Term.Rfl{}, e, xs, v, e2, h)
    case Bk.Term.Rwt{g, P, f}: wn.leaf(Bk.Term.Rwt{g, P, f}, e, xs, v, e2, h)

# the node where the walk of the body v waits
def at(+v: Bk.Term, +u: Bk.Term, -e: List<&2, Bk.Term>, h: {W.WP(v, Nil{}, Nil{}) == W.WR.waits{u, e} : W.WR}) -> K.P2({El.Term.takes(u) == True{} : Bool}, {Nv.Term.is_dead_fun(v) == Nv.Term.is_dead_fun(u) : Bool}):
  wn(v, Nil{}, Nil{}, u, e, {==}, {==}, h)
