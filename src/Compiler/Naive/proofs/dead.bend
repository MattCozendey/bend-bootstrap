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
import ./walk.bend as W
import ./arity.bend as Ar
import ./ghost2.bend as G2
import ./evn.bend as Ev
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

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
def nd.sub(e: List<&2, Bk.Term>, i: Nat, h: Ki.Yes(nds(e))) -> Ki.Yes(nd(El.Env.sub(e, i))):
  match e i:
    case Nil{} _:
      {==}
    case Con{+x, +rest} 0n:
      Ki.and.l(nd(x), nds(rest), h)
    case Con{+x, +rest} 1n+j:
      nd.sub(rest, j, Ki.and.r(nd(x), nds(rest), h))

# v is a node, and u finds the deadness of its argument after xs
def WN(+u: Bk.Term, xs: List<&2, El.Arg>, +v: Bk.Term) -> Data:
  Ki.P2(Ki.Yes(El.Term.takes(v)), {Nv.Term.dead_at(u, Ar.alen(xs)) == Nv.Term.dead_at(v, 0n) : Bool})

def leaf.no(-X: Type, -u: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, El.Arg>, -v: Bk.Term, -e2: List<&2, Bk.Term>, h: {W.WR.leaf{u, e, xs} == W.WR.waits{v, e2} : W.WR}) -> X:
  Ki.ff(X, (%h : {Ar.is_wait(W.WR.leaf{u, e, xs}) == Ar.is_wait(_) : Bool}; {==}))

def none.no(-X: Type, -v: Bk.Term, -e2: List<&2, Bk.Term>, -w: W.WR, n: {w == W.WR.none{} : W.WR}, h: {w == W.WR.waits{v, e2} : W.WR}) -> X:
  Ki.ff(X, (%h : {Ar.is_wait(W.WR.none{}) == Ar.is_wait(_) : Bool}; %Equal.sym(W.WR, w, W.WR.none{}, n) : {Ar.is_wait(W.WR.none{}) == Ar.is_wait(_) : Bool}; {==}))

def node.of(w: W.WR) -> Bk.Term:
  match w:
    case W.WR.waits{u, _}:
      u
    case _:
      Bk.Term.Efq{}

# the walk waits at once
def wn.nil(+u: Bk.Term, -e: List<&2, Bk.Term>, +v: Bk.Term, -e2: List<&2, Bk.Term>, hu: Ki.Yes(El.Term.takes(u)), h: {W.WR.waits{u, e} == W.WR.waits{v, e2} : W.WR}) -> WN(u, Nil{}, v):
  %h : WN(u, Nil{}, node.of(_))
  (hu, {==})

def wn(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +v: Bk.Term, -e2: List<&2, Bk.Term>, +he: Ki.Yes(nds(e)), +hx: Ki.Yes(ndx(xs)), h: {W.WP(u, e, xs) == W.WR.waits{v, e2} : W.WR}) -> WN(u, xs, v):
  match u xs:
    case Bk.Term.Lam{+p, +f} Nil{}:
      wn.nil(u, e, v, e2, {==}, h)
    case Bk.Term.Lam{+p, +f} Con{El.Arg{+q, +x}, +rest}:
      By.bool(El.Quan.binds(p, q, x), b => @h2: {W.WP.if(b, W.WP(f, Con{x, e}, rest)) == W.WR.waits{v, e2} : W.WR} -> WN(f, rest, v), h2 => wn(f, Con{x, e}, rest, v, e2, Ki.and.i(nd(x), nds(e), Ki.and.l(nd(x), ndx(rest), hx), he), Ki.and.r(nd(x), ndx(rest), hx), h2), h2 => none.no(WN(f, rest, v), v, e2, W.WR.none{}, {==}, h2))(h)
    case Bk.Term.Prj{+f} Nil{}:
      wn.nil(u, e, v, e2, {==}, h)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, +x}, +rest}:
      none.no(WN(u, xs, v), v, e2, W.WP(u, e, xs), Ev.prj.wn(x, f, e, q, rest, Bo.and.fr(El.Quan.live(q), G2.isT(x), Ki.not.t(G2.isT(x), Ki.and.l(Bool.not(G2.isT(x)), Bool.not(G2.isL(x)), Ki.and.l(nd(x), ndx(rest), hx))))), h)
    case Bk.Term.Mat{+k, +a, +m} Nil{}:
      wn.nil(u, e, v, e2, {==}, h)
    case Bk.Term.Mat{+k, +a, +m} Con{El.Arg{+q, +x}, +rest}:
      none.no(WN(u, xs, v), v, e2, W.WP(u, e, xs), Ev.mat.wn(x, k, a, m, e, q, rest, Bo.and.fr(El.Quan.live(q), G2.isL(x), Ki.not.t(G2.isL(x), Ki.and.r(Bool.not(G2.isT(x)), Bool.not(G2.isL(x)), Ki.and.l(nd(x), ndx(rest), hx))))), h)
    case Bk.Term.Efq{} Nil{}:
      wn.nil(u, e, v, e2, {==}, h)
    case Bk.Term.Efq{} Con{+a, +rest}:
      none.no(WN(u, xs, v), v, e2, W.WR.none{}, {==}, h)
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i}} +ys:
      +t1: El.Arg = El.Arg{q, El.Env.sub(e, i)}
      By.bool(Te.takes.head(f), b2 => @h3: {W.WP.app(b2, W.WP(f, e, Con{t1, ys}), u, e, ys) == W.WR.waits{v, e2} : W.WR} -> WN(f, Con{t1, ys}, v), h3 => wn(f, e, Con{t1, ys}, v, e2, he, Ki.and.i(nd(El.Env.sub(e, i)), ndx(ys), nd.sub(e, i, he), hx), h3), h3 => leaf.no(WN(f, Con{t1, ys}, v), u, e, ys, v, e2, h3))(h)
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Var{+z0} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Ref{+z0} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Ann{+z0, +z1} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Typ{+z0} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Min{+z0, +z1} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Enu{+z0} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Lab{+z0} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Rfl{} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      leaf.no(WN(u, ys, v), u, e, ys, v, e2, h)
