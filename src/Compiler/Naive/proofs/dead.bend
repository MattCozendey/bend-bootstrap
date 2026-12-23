# Naive: the node where the walk of a def with no argument waits
# ==============================================================
#
# The body of a function is this node, or it is a call of a case tree with
# variables that no binder has. No Prj and no Mat looks into such a variable, so
# the walk goes only through Lams, and Term.dead_at finds the node.

import Base
import ../../../Book/impl.bend as Bk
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
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Bool.and(nd(x), nds(rest))

def ndx(xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, +x}, rest}:
      Bool.and(nd(x), ndx(rest))

def not.f(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def nd.t(+x: Bk.Term, h: {nd(x) == True{} : Bool}) -> {G2.isT(x) == False{} : Bool}:
  not.f(G2.isT(x), K.and.l(Bool.not(G2.isT(x)), Bool.not(G2.isL(x)), h))

def nd.l(+x: Bk.Term, h: {nd(x) == True{} : Bool}) -> {G2.isL(x) == False{} : Bool}:
  not.f(G2.isL(x), K.and.r(Bool.not(G2.isT(x)), Bool.not(G2.isL(x)), h))

def nd.sub(e: List<&2, Bk.Term>, i: Nat, h: {nds(e) == True{} : Bool}) -> {nd(El.Env.sub(e, i)) == True{} : Bool}:
  match e i:
    case Nil{} _:
      {==}
    case Con{+x, +rest} 0n:
      K.and.l(nd(x), nds(rest), h)
    case Con{+x, +rest} 1n+j:
      nd.sub(rest, j, K.and.r(nd(x), nds(rest), h))

def and.f(b: Bool, -c: Bool, h: {c == False{} : Bool}) -> {Bool.and(b, c) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

# v is a node, and u finds the deadness of its argument after xs
def WN(+u: Bk.Term, xs: List<&2, El.Arg>, +v: Bk.Term) -> Data:
  K.P2({El.Term.takes(v) == True{} : Bool}, {Nv.Term.dead_at(u, Ar.alen(xs)) == Nv.Term.dead_at(v, 0n) : Bool})

def leaf.no(-X: Type, -u: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, El.Arg>, -v: Bk.Term, -e2: List<&2, Bk.Term>, h: {W.WR.leaf{u, e, xs} == W.WR.waits{v, e2} : W.WR}) -> X:
  K.ff(X, Equal.cong(W.WR, Bool, w => Ar.is_wait(w), W.WR.leaf{u, e, xs}, W.WR.waits{v, e2}, h))

def none.no(-X: Type, -v: Bk.Term, -e2: List<&2, Bk.Term>, -w: W.WR, n: {w == W.WR.none{} : W.WR}, h: {w == W.WR.waits{v, e2} : W.WR}) -> X:
  K.ff(X, Equal.cong(W.WR, Bool, z => Ar.is_wait(z), W.WR.none{}, W.WR.waits{v, e2}, Equal.trans(W.WR, W.WR.none{}, w, W.WR.waits{v, e2}, Equal.sym(W.WR, w, W.WR.none{}, n), h)))

def node.of(w: W.WR) -> Bk.Term:
  match w:
    case W.WR.waits{u, _}:
      u
    case _:
      Bk.Term.Efq{}

# the walk waits at once
def wn.nil(+u: Bk.Term, -e: List<&2, Bk.Term>, +v: Bk.Term, -e2: List<&2, Bk.Term>, hu: {El.Term.takes(u) == True{} : Bool}, h: {W.WR.waits{u, e} == W.WR.waits{v, e2} : W.WR}) -> WN(u, Nil{}, v):
  %Equal.cong(W.WR, Bk.Term, w => node.of(w), W.WR.waits{u, e}, W.WR.waits{v, e2}, h) : WN(u, Nil{}, _)
  (hu, {==})

def wn.lam(b: Bool, -f: Bk.Term, -rest: List<&2, El.Arg>, +v: Bk.Term, -e2: List<&2, Bk.Term>, -r: W.WR, h: {W.WP.if(b, r) == W.WR.waits{v, e2} : W.WR}, g: @hr: {r == W.WR.waits{v, e2} : W.WR} -> WN(f, rest, v)) -> WN(f, rest, v):
  match b:
    case True{}:
      g(h)
    case False{}:
      none.no(WN(f, rest, v), v, e2, W.WR.none{}, {==}, h)

def wn.app(b: Bool, -f: Bk.Term, -xs: List<&2, El.Arg>, +v: Bk.Term, -e2: List<&2, Bk.Term>, -r: W.WR, -u: Bk.Term, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>, h: {W.WP.app(b, r, u, e, ys) == W.WR.waits{v, e2} : W.WR}, g: @hr: {r == W.WR.waits{v, e2} : W.WR} -> WN(f, xs, v)) -> WN(f, xs, v):
  match b:
    case True{}:
      g(h)
    case False{}:
      leaf.no(WN(f, xs, v), u, e, ys, v, e2, h)

def wn(u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +v: Bk.Term, -e2: List<&2, Bk.Term>, +he: {nds(e) == True{} : Bool}, +hx: {ndx(xs) == True{} : Bool}, h: {W.WP(u, e, xs) == W.WR.waits{v, e2} : W.WR}) -> WN(u, xs, v):
  match u xs:
    case Bk.Term.Lam{+p, +f} Nil{}:
      wn.nil(Bk.Term.Lam{p, f}, e, v, e2, {==}, h)
    case Bk.Term.Lam{+p, +f} Con{El.Arg{+q, +x}, +rest}:
      wn.lam(El.Quan.binds(p, q, x), f, rest, v, e2, W.WP(f, Con{x, e}, rest), h, g => wn(f, Con{x, e}, rest, v, e2, K.and.i(nd(x), nds(e), K.and.l(nd(x), ndx(rest), hx), he), K.and.r(nd(x), ndx(rest), hx), g))
    case Bk.Term.Prj{+f} Nil{}:
      wn.nil(Bk.Term.Prj{f}, e, v, e2, {==}, h)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, +x}, +rest}:
      none.no(WN(Bk.Term.Prj{f}, Con{El.Arg{q, x}, rest}, v), v, e2, W.WP(Bk.Term.Prj{f}, e, Con{El.Arg{q, x}, rest}), Ev.prj.wn(x, f, e, q, rest, and.f(El.Quan.live(q), G2.isT(x), nd.t(x, K.and.l(nd(x), ndx(rest), hx)))), h)
    case Bk.Term.Mat{+k, +a, +m} Nil{}:
      wn.nil(Bk.Term.Mat{k, a, m}, e, v, e2, {==}, h)
    case Bk.Term.Mat{+k, +a, +m} Con{El.Arg{+q, +x}, +rest}:
      none.no(WN(Bk.Term.Mat{k, a, m}, Con{El.Arg{q, x}, rest}, v), v, e2, W.WP(Bk.Term.Mat{k, a, m}, e, Con{El.Arg{q, x}, rest}), Ev.mat.wn(x, k, a, m, e, q, rest, and.f(El.Quan.live(q), G2.isL(x), nd.l(x, K.and.l(nd(x), ndx(rest), hx)))), h)
    case Bk.Term.Efq{} Nil{}:
      wn.nil(Bk.Term.Efq{}, e, v, e2, {==}, h)
    case Bk.Term.Efq{} Con{+a, +rest}:
      none.no(WN(Bk.Term.Efq{}, Con{a, rest}, v), v, e2, W.WR.none{}, {==}, h)
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i}} +ys:
      wn.app(El.Term.takes(El.Term.head(f)), f, Con{El.Arg{q, El.Env.sub(e, i)}, ys}, v, e2, W.WP(f, e, Con{El.Arg{q, El.Env.sub(e, i)}, ys}), Bk.Term.App{q, f, Bk.Term.Var{i}}, e, ys, h,
        g => wn(f, e, Con{El.Arg{q, El.Env.sub(e, i)}, ys}, v, e2, he, K.and.i(nd(El.Env.sub(e, i)), ndx(ys), nd.sub(e, i, he), hx), g))
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, ys, v), Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, ys, v), Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, ys, v), Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, ys, v), Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, ys, v), Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, ys, v), Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, ys, v), Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, ys, v), Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, ys, v), Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, ys, v), Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, ys, v), Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, ys, v), Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, ys, v), Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, ys, v), Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Efq{}}, ys, v), Bk.Term.App{q, f, Bk.Term.Efq{}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, ys, v), Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Rfl{}}, ys, v), Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      leaf.no(WN(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, ys, v), Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e, ys, v, e2, h)
    case Bk.Term.Var{+z0} +ys:
      leaf.no(WN(Bk.Term.Var{z0}, ys, v), Bk.Term.Var{z0}, e, ys, v, e2, h)
    case Bk.Term.Ref{+z0} +ys:
      leaf.no(WN(Bk.Term.Ref{z0}, ys, v), Bk.Term.Ref{z0}, e, ys, v, e2, h)
    case Bk.Term.Ann{+z0, +z1} +ys:
      leaf.no(WN(Bk.Term.Ann{z0, z1}, ys, v), Bk.Term.Ann{z0, z1}, e, ys, v, e2, h)
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      leaf.no(WN(Bk.Term.Let{z0, z1, z2}, ys, v), Bk.Term.Let{z0, z1, z2}, e, ys, v, e2, h)
    case Bk.Term.Typ{+z0} +ys:
      leaf.no(WN(Bk.Term.Typ{z0}, ys, v), Bk.Term.Typ{z0}, e, ys, v, e2, h)
    case Bk.Term.Min{+z0, +z1} +ys:
      leaf.no(WN(Bk.Term.Min{z0, z1}, ys, v), Bk.Term.Min{z0, z1}, e, ys, v, e2, h)
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      leaf.no(WN(Bk.Term.All{z0, z1, z2}, ys, v), Bk.Term.All{z0, z1, z2}, e, ys, v, e2, h)
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      leaf.no(WN(Bk.Term.Sig{z0, z1, z2}, ys, v), Bk.Term.Sig{z0, z1, z2}, e, ys, v, e2, h)
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      leaf.no(WN(Bk.Term.Tup{z0, z1, z2}, ys, v), Bk.Term.Tup{z0, z1, z2}, e, ys, v, e2, h)
    case Bk.Term.Enu{+z0} +ys:
      leaf.no(WN(Bk.Term.Enu{z0}, ys, v), Bk.Term.Enu{z0}, e, ys, v, e2, h)
    case Bk.Term.Lab{+z0} +ys:
      leaf.no(WN(Bk.Term.Lab{z0}, ys, v), Bk.Term.Lab{z0}, e, ys, v, e2, h)
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      leaf.no(WN(Bk.Term.Eql{z0, z1, z2}, ys, v), Bk.Term.Eql{z0, z1, z2}, e, ys, v, e2, h)
    case Bk.Term.Rfl{} +ys:
      leaf.no(WN(Bk.Term.Rfl{}, ys, v), Bk.Term.Rfl{}, e, ys, v, e2, h)
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      leaf.no(WN(Bk.Term.Rwt{z0, z1, z2}, ys, v), Bk.Term.Rwt{z0, z1, z2}, e, ys, v, e2, h)

# the node where the walk of the body v waits
def at(+v: Bk.Term, +u: Bk.Term, -e: List<&2, Bk.Term>, h: {W.WP(v, Nil{}, Nil{}) == W.WR.waits{u, e} : W.WR}) -> K.P2({El.Term.takes(u) == True{} : Bool}, {Nv.Term.is_dead_fun(v) == Nv.Term.is_dead_fun(u) : Bool}):
  wn(v, Nil{}, Nil{}, u, e, {==}, {==}, h)
