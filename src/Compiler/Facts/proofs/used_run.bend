# Facts: a run reads only the defs that its term can reach
# =======================================================
#
# Two books that give the same def for each name of a list, with all names of these defs in the
# list, run a term with names of the list alike.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/proof.bend as Np
import ../../Build/proofs/kit.bend as K
import ./used_names.bend as N

# Terms with names of the list
# ----------------------------

def envs(e: List<&2, Bk.Term>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match e:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Bool.and(N.known(t, N), envs(rest, N))

def args(xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, t}, rest}:
      Bool.and(N.known(t, N), args(rest, N))

def one(m: Maybe<Bk.Term>, N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{t}:
      N.known(t, N)
    case None{}:
      True{}

def two(m: Maybe<Maybe<Bk.Term>>, N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{r}:
      one(r, N)
    case None{}:
      True{}

def shift(t: Bk.Term, +d: Nat, +c: Nat, +N: List<&2, List<&2, Word(8n)>>, +hh: {N.known(t, N) == True{} : Bool}) -> {N.known(El.Term.shift(t, d, c), N) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      hh
    case Bk.Term.Ann{+x, +T}:
      N.both(N.known(El.Term.shift(x, d, c), N), N.known(El.Term.shift(T, d, c), N), shift(x, d, c, N, Np.and.l(N.known(x, N), N.known(T, N), hh)), shift(T, d, c, N, Np.and.r(N.known(x, N), N.known(T, N), hh)))
    case Bk.Term.Let{+q, +v, +f}:
      N.both(N.known(El.Term.shift(v, d, c), N), N.known(El.Term.shift(f, d, 1n+c), N), shift(v, d, c, N, Np.and.l(N.known(v, N), N.known(f, N), hh)), shift(f, d, 1n+c, N, Np.and.r(N.known(v, N), N.known(f, N), hh)))
    case Bk.Term.Typ{+q}:
      shift(q, d, c, N, hh)
    case Bk.Term.Min{+a, +b}:
      N.both(N.known(El.Term.shift(a, d, c), N), N.known(El.Term.shift(b, d, c), N), shift(a, d, c, N, Np.and.l(N.known(a, N), N.known(b, N), hh)), shift(b, d, c, N, Np.and.r(N.known(a, N), N.known(b, N), hh)))
    case Bk.Term.All{+q, +A, +B}:
      N.both(N.known(El.Term.shift(A, d, c), N), N.known(El.Term.shift(B, d, 1n+c), N), shift(A, d, c, N, Np.and.l(N.known(A, N), N.known(B, N), hh)), shift(B, d, 1n+c, N, Np.and.r(N.known(A, N), N.known(B, N), hh)))
    case Bk.Term.Lam{+q, +f}:
      shift(f, d, 1n+c, N, hh)
    case Bk.Term.App{+q, +f, +x}:
      N.both(N.known(El.Term.shift(f, d, c), N), N.known(El.Term.shift(x, d, c), N), shift(f, d, c, N, Np.and.l(N.known(f, N), N.known(x, N), hh)), shift(x, d, c, N, Np.and.r(N.known(f, N), N.known(x, N), hh)))
    case Bk.Term.Sig{+q, +A, +B}:
      N.both(N.known(El.Term.shift(A, d, c), N), N.known(El.Term.shift(B, d, 1n+c), N), shift(A, d, c, N, Np.and.l(N.known(A, N), N.known(B, N), hh)), shift(B, d, 1n+c, N, Np.and.r(N.known(A, N), N.known(B, N), hh)))
    case Bk.Term.Tup{+q, +a, +b}:
      N.both(N.known(El.Term.shift(a, d, c), N), N.known(El.Term.shift(b, d, c), N), shift(a, d, c, N, Np.and.l(N.known(a, N), N.known(b, N), hh)), shift(b, d, c, N, Np.and.r(N.known(a, N), N.known(b, N), hh)))
    case Bk.Term.Prj{+h0}:
      shift(h0, d, c, N, hh)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h0, +m0}:
      N.both(N.known(El.Term.shift(h0, d, c), N), N.known(El.Term.shift(m0, d, c), N), shift(h0, d, c, N, Np.and.l(N.known(h0, N), N.known(m0, N), hh)), shift(m0, d, c, N, Np.and.r(N.known(h0, N), N.known(m0, N), hh)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      N.both(N.known(El.Term.shift(a, d, c), N), Bool.and(N.known(El.Term.shift(b, d, c), N), N.known(El.Term.shift(T, d, c), N)), shift(a, d, c, N, Np.and.l(N.known(a, N), Bool.and(N.known(b, N), N.known(T, N)), hh)), N.both(N.known(El.Term.shift(b, d, c), N), N.known(El.Term.shift(T, d, c), N), shift(b, d, c, N, Np.and.l(N.known(b, N), N.known(T, N), Np.and.r(N.known(a, N), Bool.and(N.known(b, N), N.known(T, N)), hh))), shift(T, d, c, N, Np.and.r(N.known(b, N), N.known(T, N), Np.and.r(N.known(a, N), Bool.and(N.known(b, N), N.known(T, N)), hh)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e0, +P, +f}:
      N.both(N.known(El.Term.shift(e0, d, c), N), Bool.and(N.known(El.Term.shift(P, d, 2n+c), N), N.known(El.Term.shift(f, d, c), N)), shift(e0, d, c, N, Np.and.l(N.known(e0, N), Bool.and(N.known(P, N), N.known(f, N)), hh)), N.both(N.known(El.Term.shift(P, d, 2n+c), N), N.known(El.Term.shift(f, d, c), N), shift(P, d, 2n+c, N, Np.and.l(N.known(P, N), N.known(f, N), Np.and.r(N.known(e0, N), Bool.and(N.known(P, N), N.known(f, N)), hh))), shift(f, d, c, N, Np.and.r(N.known(P, N), N.known(f, N), Np.and.r(N.known(e0, N), Bool.and(N.known(P, N), N.known(f, N)), hh)))))

def sub(e: List<&2, Bk.Term>, i: Nat, +N: List<&2, List<&2, Word(8n)>>, +h: {envs(e, N) == True{} : Bool}) -> {N.known(El.Env.sub(e, i), N) == True{} : Bool}:
  match e i:
    case Nil{} j:
      {==}
    case Con{+x, +rest} 0n:
      Np.and.l(N.known(x, N), envs(rest, N), h)
    case Con{+x, +rest} 1n+j:
      sub(rest, j, N, Np.and.r(N.known(x, N), envs(rest, N), h))

def lift.at(b: Bool, -i: Nat, -v: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(v, N) == True{} : Bool}) -> {N.known(El.Term.lift.at(b, i, v), N) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def lift(+e: List<&2, Bk.Term>, d: Nat, +i: Nat, +N: List<&2, List<&2, Word(8n)>>, +h: {envs(e, N) == True{} : Bool}) -> {N.known(El.Term.lift(e, d, i), N) == True{} : Bool}:
  match d:
    case 0n:
      sub(e, i, N, h)
    case 1n++p:
      lift.at(Nat.is_lt(i, 1n+p), i, El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n), N, shift(El.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n, N, sub(e, Nat.sub(i, 1n+p), N, h)))

def subst(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +N: List<&2, List<&2, Word(8n)>>, +hh: {N.known(t, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}) -> {N.known(El.Term.subst(t, e, d), N) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      lift(e, d, i, N, g)
    case Bk.Term.Ref{+k}:
      hh
    case Bk.Term.Ann{+x, +T}:
      N.both(N.known(El.Term.subst(x, e, d), N), N.known(El.Term.subst(T, e, d), N), subst(x, e, d, N, Np.and.l(N.known(x, N), N.known(T, N), hh), g), subst(T, e, d, N, Np.and.r(N.known(x, N), N.known(T, N), hh), g))
    case Bk.Term.Let{+q, +v, +f}:
      N.both(N.known(El.Term.subst(v, e, d), N), N.known(El.Term.subst(f, e, 1n+d), N), subst(v, e, d, N, Np.and.l(N.known(v, N), N.known(f, N), hh), g), subst(f, e, 1n+d, N, Np.and.r(N.known(v, N), N.known(f, N), hh), g))
    case Bk.Term.Typ{+q}:
      subst(q, e, d, N, hh, g)
    case Bk.Term.Min{+a, +b}:
      N.both(N.known(El.Term.subst(a, e, d), N), N.known(El.Term.subst(b, e, d), N), subst(a, e, d, N, Np.and.l(N.known(a, N), N.known(b, N), hh), g), subst(b, e, d, N, Np.and.r(N.known(a, N), N.known(b, N), hh), g))
    case Bk.Term.All{+q, +A, +B}:
      N.both(N.known(El.Term.subst(A, e, d), N), N.known(El.Term.subst(B, e, 1n+d), N), subst(A, e, d, N, Np.and.l(N.known(A, N), N.known(B, N), hh), g), subst(B, e, 1n+d, N, Np.and.r(N.known(A, N), N.known(B, N), hh), g))
    case Bk.Term.Lam{+q, +f}:
      subst(f, e, 1n+d, N, hh, g)
    case Bk.Term.App{+q, +f, +x}:
      N.both(N.known(El.Term.subst(f, e, d), N), N.known(El.Term.subst(x, e, d), N), subst(f, e, d, N, Np.and.l(N.known(f, N), N.known(x, N), hh), g), subst(x, e, d, N, Np.and.r(N.known(f, N), N.known(x, N), hh), g))
    case Bk.Term.Sig{+q, +A, +B}:
      N.both(N.known(El.Term.subst(A, e, d), N), N.known(El.Term.subst(B, e, 1n+d), N), subst(A, e, d, N, Np.and.l(N.known(A, N), N.known(B, N), hh), g), subst(B, e, 1n+d, N, Np.and.r(N.known(A, N), N.known(B, N), hh), g))
    case Bk.Term.Tup{+q, +a, +b}:
      N.both(N.known(El.Term.subst(a, e, d), N), N.known(El.Term.subst(b, e, d), N), subst(a, e, d, N, Np.and.l(N.known(a, N), N.known(b, N), hh), g), subst(b, e, d, N, Np.and.r(N.known(a, N), N.known(b, N), hh), g))
    case Bk.Term.Prj{+h0}:
      subst(h0, e, d, N, hh, g)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h0, +m0}:
      N.both(N.known(El.Term.subst(h0, e, d), N), N.known(El.Term.subst(m0, e, d), N), subst(h0, e, d, N, Np.and.l(N.known(h0, N), N.known(m0, N), hh), g), subst(m0, e, d, N, Np.and.r(N.known(h0, N), N.known(m0, N), hh), g))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      N.both(N.known(El.Term.subst(a, e, d), N), Bool.and(N.known(El.Term.subst(b, e, d), N), N.known(El.Term.subst(T, e, d), N)), subst(a, e, d, N, Np.and.l(N.known(a, N), Bool.and(N.known(b, N), N.known(T, N)), hh), g), N.both(N.known(El.Term.subst(b, e, d), N), N.known(El.Term.subst(T, e, d), N), subst(b, e, d, N, Np.and.l(N.known(b, N), N.known(T, N), Np.and.r(N.known(a, N), Bool.and(N.known(b, N), N.known(T, N)), hh)), g), subst(T, e, d, N, Np.and.r(N.known(b, N), N.known(T, N), Np.and.r(N.known(a, N), Bool.and(N.known(b, N), N.known(T, N)), hh)), g)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e0, +P, +f}:
      N.both(N.known(El.Term.subst(e0, e, d), N), Bool.and(N.known(El.Term.subst(P, e, 2n+d), N), N.known(El.Term.subst(f, e, d), N)), subst(e0, e, d, N, Np.and.l(N.known(e0, N), Bool.and(N.known(P, N), N.known(f, N)), hh), g), N.both(N.known(El.Term.subst(P, e, 2n+d), N), N.known(El.Term.subst(f, e, d), N), subst(P, e, 2n+d, N, Np.and.l(N.known(P, N), N.known(f, N), Np.and.r(N.known(e0, N), Bool.and(N.known(P, N), N.known(f, N)), hh)), g), subst(f, e, d, N, Np.and.r(N.known(P, N), N.known(f, N), Np.and.r(N.known(e0, N), Bool.and(N.known(P, N), N.known(f, N)), hh)), g)))

def inst(+f: Bk.Term, +v: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(f, N) == True{} : Bool}, g: {N.known(v, N) == True{} : Bool}) -> {N.known(El.Term.inst(f, v), N) == True{} : Bool}:
  subst(f, Con{v, Nil{}}, 0n, N, h, N.both(N.known(v, N), True{}, g, {==}))

def spine(xs: List<&2, El.Arg>, +t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +h: {args(xs, N) == True{} : Bool}, g: {N.known(t, N) == True{} : Bool}) -> {N.known(El.Term.spine(xs, t), N) == True{} : Bool}:
  match xs:
    case Nil{}:
      g
    case Con{El.Arg{+q, +x}, +rest}:
      spine(rest, Bk.Term.App{q, t, x}, N, Np.and.r(N.known(x, N), args(rest, N), h), N.both(N.known(t, N), N.known(x, N), g, Np.and.l(N.known(x, N), args(rest, N), h)))

def head(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(t, N) == True{} : Bool}) -> {N.known(El.Term.head(t), N) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      head(f, N, Np.and.l(N.known(f, N), N.known(x, N), h))
    case Bk.Term.Var{+z0}:
      h
    case Bk.Term.Ref{+z0}:
      h
    case Bk.Term.Ann{+z0, +z1}:
      h
    case Bk.Term.Let{+z0, +z1, +z2}:
      h
    case Bk.Term.Typ{+z0}:
      h
    case Bk.Term.Min{+z0, +z1}:
      h
    case Bk.Term.All{+z0, +z1, +z2}:
      h
    case Bk.Term.Lam{+z0, +z1}:
      h
    case Bk.Term.Sig{+z0, +z1, +z2}:
      h
    case Bk.Term.Tup{+z0, +z1, +z2}:
      h
    case Bk.Term.Prj{+z0}:
      h
    case Bk.Term.Enu{+z0}:
      h
    case Bk.Term.Lab{+z0}:
      h
    case Bk.Term.Mat{+z0, +z1, +z2}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{+z0, +z1, +z2}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      h

def spread(t: Bk.Term, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(t, N) == True{} : Bool}, g: {args(xs, N) == True{} : Bool}) -> {args(El.Term.args(t, xs), N) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      spread(f, Con{El.Arg{q, x}, xs}, N, Np.and.l(N.known(f, N), N.known(x, N), h), N.both(N.known(x, N), args(xs, N), Np.and.r(N.known(f, N), N.known(x, N), h), g))
    case Bk.Term.Var{+z0}:
      g
    case Bk.Term.Ref{+z0}:
      g
    case Bk.Term.Ann{+z0, +z1}:
      g
    case Bk.Term.Let{+z0, +z1, +z2}:
      g
    case Bk.Term.Typ{+z0}:
      g
    case Bk.Term.Min{+z0, +z1}:
      g
    case Bk.Term.All{+z0, +z1, +z2}:
      g
    case Bk.Term.Lam{+z0, +z1}:
      g
    case Bk.Term.Sig{+z0, +z1, +z2}:
      g
    case Bk.Term.Tup{+z0, +z1, +z2}:
      g
    case Bk.Term.Prj{+z0}:
      g
    case Bk.Term.Enu{+z0}:
      g
    case Bk.Term.Lab{+z0}:
      g
    case Bk.Term.Mat{+z0, +z1, +z2}:
      g
    case Bk.Term.Efq{}:
      g
    case Bk.Term.Eql{+z0, +z1, +z2}:
      g
    case Bk.Term.Rfl{}:
      g
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      g

# Calls
# -----

def walk.if(b: Bool, r: Maybe<Maybe<Bk.Term>>, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}) -> {two(El.Eval.walk.if(b, r), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def walk.pick(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}, g: {two(s, N) == True{} : Bool}) -> {two(El.Eval.walk.pick(b, r, s), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      g

def walk.app(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}, g: {N.known(u, N) == True{} : Bool}) -> {two(El.Eval.walk.app(b, r, u), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      g

def walk.leaf(b: Bool, xs: List<&2, El.Arg>, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, g: {N.known(u, N) == True{} : Bool}) -> {two(El.Eval.walk.leaf(b, xs, u), N) == True{} : Bool}:
  match b xs:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      {==}
    case False{} _:
      g

def leaf(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(t, N) == True{} : Bool}, g: {envs(e, N) == True{} : Bool}, k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk.leaf(El.Term.takes(t), xs, El.Term.spine(xs, El.Term.subst(t, e, 0n))), N) == True{} : Bool}:
  walk.leaf(El.Term.takes(t), xs, El.Term.spine(xs, El.Term.subst(t, e, 0n)), N, spine(xs, El.Term.subst(t, e, 0n), N, k, subst(t, e, 0n, N, h, g)))

def walk(t: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(t, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}, +k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk(t, e, xs), N) == True{} : Bool}:
  match t xs:
    case Bk.Term.Lam{+p, +f} Con{El.Arg{+q, +x}, +rest}:
      walk.if(El.Quan.binds(p, q, x), El.Eval.walk(f, Con{x, e}, rest), N,
        walk(f, Con{x, e}, rest, N, h, N.both(N.known(x, N), envs(e, N), Np.and.l(N.known(x, N), args(rest, N), k), g), Np.and.r(N.known(x, N), args(rest, N), k)))
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Tup{+r, +a, +b}}, +rest}:
      +ab = {Np.and.l(Bool.and(N.known(a, N), N.known(b, N)), args(rest, N), k) : {Bool.and(N.known(a, N), N.known(b, N)) == True{} : Bool}}
      walk.if(El.Quan.live(q), El.Eval.walk(f, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}), N,
        walk(f, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}, N, h, g,
          N.both(N.known(a, N), Bool.and(N.known(b, N), args(rest, N)), Np.and.l(N.known(a, N), N.known(b, N), ab),
            N.both(N.known(b, N), args(rest, N), Np.and.r(N.known(a, N), N.known(b, N), ab), Np.and.r(Bool.and(N.known(a, N), N.known(b, N)), args(rest, N), k)))))
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Lab{+l}}, +rest}:
      walk.if(El.Quan.live(q), El.Eval.walk.pick(Sd.Name.is_eq(l, j), El.Eval.walk(f, e, rest), El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{l}}, rest})), N,
        walk.pick(Sd.Name.is_eq(l, j), El.Eval.walk(f, e, rest), El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{l}}, rest}), N,
          walk(f, e, rest, N, Np.and.l(N.known(f, N), N.known(m, N), h), g, k),
          walk(m, e, Con{El.Arg{q, Bk.Term.Lab{l}}, rest}, N, Np.and.r(N.known(f, N), N.known(m, N), h), g, k)))
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}} +ys:
      walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}), El.Term.spine(ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), N,
        walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}, N, Np.and.l(N.known(f, N), True{}, h), g, N.both(N.known(El.Env.sub(e, v), N), args(ys, N), sub(e, v, N, g), k)),
        spine(ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n), N, k, subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n, N, h, g)))
    case Bk.Term.Lam{+p, +f} Nil{}:
      leaf(Bk.Term.Lam{p, f}, e, Nil{}, N, h, g, k)
    case Bk.Term.Prj{+f} Nil{}:
      leaf(Bk.Term.Prj{f}, e, Nil{}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Var{z0}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Ref{z0}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Ann{z0, z1}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Let{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Typ{z0}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Min{z0, z1}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.All{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Lam{z0, z1}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.App{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Sig{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Prj{z0}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Enu{z0}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Lab{+z0}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Lab{z0}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Mat{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Efq{}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Efq{}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Eql{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Rfl{}}, rest}, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, Bk.Term.Rwt{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Nil{}:
      leaf(Bk.Term.Mat{j, f, m}, e, Nil{}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Var{z0}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Ref{z0}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Ann{z0, z1}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Let{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Typ{z0}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Min{z0, z1}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.All{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Lam{z0, z1}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.App{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Sig{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Tup{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Tup{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Prj{z0}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Enu{z0}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Mat{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Efq{}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Efq{}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Eql{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Rfl{}}, rest}, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, Bk.Term.Rwt{z0, z1, z2}}, rest}, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Efq{}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      leaf(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e, ys, N, h, g, k)
    case Bk.Term.Var{+z0} +ys:
      leaf(Bk.Term.Var{z0}, e, ys, N, h, g, k)
    case Bk.Term.Ref{+z0} +ys:
      leaf(Bk.Term.Ref{z0}, e, ys, N, h, g, k)
    case Bk.Term.Ann{+z0, +z1} +ys:
      leaf(Bk.Term.Ann{z0, z1}, e, ys, N, h, g, k)
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      leaf(Bk.Term.Let{z0, z1, z2}, e, ys, N, h, g, k)
    case Bk.Term.Typ{+z0} +ys:
      leaf(Bk.Term.Typ{z0}, e, ys, N, h, g, k)
    case Bk.Term.Min{+z0, +z1} +ys:
      leaf(Bk.Term.Min{z0, z1}, e, ys, N, h, g, k)
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      leaf(Bk.Term.All{z0, z1, z2}, e, ys, N, h, g, k)
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      leaf(Bk.Term.Sig{z0, z1, z2}, e, ys, N, h, g, k)
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      leaf(Bk.Term.Tup{z0, z1, z2}, e, ys, N, h, g, k)
    case Bk.Term.Enu{+z0} +ys:
      leaf(Bk.Term.Enu{z0}, e, ys, N, h, g, k)
    case Bk.Term.Lab{+z0} +ys:
      leaf(Bk.Term.Lab{z0}, e, ys, N, h, g, k)
    case Bk.Term.Efq{} +ys:
      leaf(Bk.Term.Efq{}, e, ys, N, h, g, k)
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      leaf(Bk.Term.Eql{z0, z1, z2}, e, ys, N, h, g, k)
    case Bk.Term.Rfl{} +ys:
      leaf(Bk.Term.Rfl{}, e, ys, N, h, g, k)
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      leaf(Bk.Term.Rwt{z0, z1, z2}, e, ys, N, h, g, k)

# Books that agree
# ----------------

def defs(m: Maybe<Bk.Def>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{Bk.Def{_, T, v, _}}:
      Bool.and(N.known(T, N), N.known(v, N))
    case None{}:
      True{}

# ds and es give the same def for each name of M, and N has all names of these defs
def Agree(M: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  match M:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      K.P2(K.P2({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}), Agree(rest, N, ds, es))

def At(+k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  K.P2({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool})

def at.if(b: Bool, -c: Bool, -j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, -N: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, e: {Sd.Name.is_eq(j, k) == b : Bool}, a: At(j, N, ds, es), g: {Bool.or(b, c) == True{} : Bool}, r: @x: {c == True{} : Bool} -> At(k, N, ds, es), q: @x: {Sd.Name.is_eq(j, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>}) -> At(k, N, ds, es):
  match b:
    case True{}:
      %q(e) : At(_, N, ds, es)
      a
    case False{}:
      r(g)

def at(M: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(M, N, ds, es), h: {N.has(M, k) == True{} : Bool}) -> At(k, N, ds, es):
  match M:
    case Nil{}:
      Np.ft(At(k, N, ds, es), h)
    case Con{+j, +rest}:
      (one, more) = a
      at.if(Sd.Name.is_eq(j, k), N.has(rest, k), j, k, N, ds, es, {==}, one, h, x => at(rest, k, N, ds, es, more, x), x => Np.name.eq(j, k, x))

def same(-k: List<&2, Word(8n)>, -N: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, a: At(k, N, ds, es)) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  K.p2.fst({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}, a)

def within(-k: List<&2, Word(8n)>, -N: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, a: At(k, N, ds, es)) -> {defs(El.Book.get(ds, k), N) == True{} : Bool}:
  K.p2.snd({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}, a)

# The walk of a call
# ------------------

def call.head.same(h: Bk.Term, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), hh: {N.known(h, N) == True{} : Bool}) -> {El.Eval.callWalk.head(ds, h, xs) == El.Eval.callWalk.head(es, h, xs) : Maybe<Maybe<Bk.Term>>}:
  match h:
    case Bk.Term.Ref{+k}:
      %same(k, N, ds, es, at(N, k, N, ds, es, a, hh)) : {El.Eval.callWalk.def(El.Book.get(ds, k), xs) == El.Eval.callWalk.def(_, xs) : Maybe<Maybe<Bk.Term>>}
      {==}
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

def call.same(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.callWalk(ds, t) == El.Eval.callWalk(es, t) : Maybe<Maybe<Bk.Term>>}:
  call.head.same(El.Term.head(t), El.Term.args(t, Nil{}), N, ds, es, a, head(t, N, h))

def call.def(m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, h: {defs(m, N) == True{} : Bool}, g: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.callWalk.def(m, xs), N) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{+k, +T, +v, +o}}:
      walk(v, Nil{}, xs, N, Np.and.r(N.known(T, N), N.known(v, N), h), {==}, g)

def call.head.in(h: Bk.Term, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), hh: {N.known(h, N) == True{} : Bool}, g: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.callWalk.head(ds, h, xs), N) == True{} : Bool}:
  match h:
    case Bk.Term.Ref{+k}:
      call.def(El.Book.get(ds, k), xs, N, within(k, N, ds, es, at(N, k, N, ds, es, a, hh)), g)
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

def call.in(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {two(El.Eval.callWalk(ds, t), N) == True{} : Bool}:
  call.head.in(El.Term.head(t), El.Term.args(t, Nil{}), N, ds, es, a, head(t, N, h), spread(t, Nil{}, N, h, {==}))

# Values
# ------

def vals.same(t: Bk.Term, b: Bool, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.vals(ds, t, b) == El.Eval.vals(es, t, b) : Bool}:
  match t:
    case Bk.Term.Tup{+q, +x, +y}:
      match b:
        case True{}:
          {==}
        case False{}:
          %vals.same(x, False{}, N, ds, es, a, Np.and.l(N.known(x, N), N.known(y, N), h)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), El.Eval.vals(ds, y, False{})) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Eval.vals(es, y, False{})) : Bool}
          %vals.same(y, False{}, N, ds, es, a, Np.and.r(N.known(x, N), N.known(y, N), h)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), El.Eval.vals(ds, y, False{})) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), _) : Bool}
          {==}
    case Bk.Term.App{+q, +f, +x}:
      +l = {El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Bool}
      %vals.same(f, True{}, N, ds, es, a, Np.and.l(N.known(f, N), N.known(x, N), h)) : {l == El.Eval.vals.app(b, Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(es, x, False{}))), El.Eval.callWalk(es, Bk.Term.App{q, f, x})) : Bool}
      %vals.same(x, False{}, N, ds, es, a, Np.and.r(N.known(f, N), N.known(x, N), h)) : {l == El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), _)), El.Eval.callWalk(es, Bk.Term.App{q, f, x})) : Bool}
      %call.same(Bk.Term.App{q, f, x}, N, ds, es, a, h) : {l == El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), _) : Bool}
      {==}
    case Bk.Term.Ref{+k}:
      %call.same(Bk.Term.Ref{k}, N, ds, es, a, h) : {El.Eval.vals.ref(b, El.Eval.callWalk(ds, Bk.Term.Ref{k})) == El.Eval.vals.ref(b, _) : Bool}
      {==}
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

# Steps
# -----

def run.same(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.call(ds, t) == El.Eval.call(es, t) : Maybe<Bk.Term>}:
  %vals.same(t, True{}, N, ds, es, a, h) : {El.Eval.call(ds, t) == El.Eval.call.if(_, El.Eval.callWalk(es, t)) : Maybe<Bk.Term>}
  %call.same(t, N, ds, es, a, h) : {El.Eval.call(ds, t) == El.Eval.call.if(El.Eval.vals(ds, t, True{}), _) : Maybe<Bk.Term>}
  {==}

def run.if(b: Bool, r: Maybe<Maybe<Bk.Term>>, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}) -> {one(El.Eval.call.if(b, r), N) == True{} : Bool}:
  match b r:
    case True{} Some{Some{+u}}:
      h
    case True{} Some{None{}}:
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def run.in(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {one(El.Eval.call(ds, t), N) == True{} : Bool}:
  run.if(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t), N, call.in(t, N, ds, es, a, h))

def redex.if(b: Bool, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(u, N) == True{} : Bool}) -> {one(El.Eval.redex.if(b, u), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def redex.pick(b: Bool, -u: Bk.Term, -v: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(u, N) == True{} : Bool}, g: {N.known(v, N) == True{} : Bool}) -> {N.known(El.Eval.redex.pick(b, u, v), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      g

def Redex(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  K.P2({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool})

def redex.other(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> K.P2({El.Eval.call(ds, t) == El.Eval.call(es, t) : Maybe<Bk.Term>}, {one(El.Eval.call(ds, t), N) == True{} : Bool}):
  Tuple{run.same(t, N, ds, es, a, h), run.in(t, N, ds, es, a, h)}

def redex(+q: Bk.Quan, f: Bk.Term, x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(f, N) == True{} : Bool}, +g: {N.known(x, N) == True{} : Bool}) -> Redex(q, f, x, N, ds, es):
  match f x:
    case Bk.Term.Lam{+p, +b} +y:
      Tuple{{==}, redex.if(El.Quan.binds(p, q, y), El.Term.inst(b, y), N, inst(b, y, N, h, g))}
    case Bk.Term.Prj{+u} Bk.Term.Tup{+r, +c, +b}:
      Tuple{{==}, redex.if(El.Quan.live(q), Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), u, c}, b}, N,
        N.both(Bool.and(N.known(u, N), N.known(c, N)), N.known(b, N), N.both(N.known(u, N), N.known(c, N), h, Np.and.l(N.known(c, N), N.known(b, N), g)), Np.and.r(N.known(c, N), N.known(b, N), g)))}
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Lab{+j}:
      Tuple{{==}, redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(j, k), u, Bk.Term.App{q, m, Bk.Term.Lab{j}}), N,
        redex.pick(Sd.Name.is_eq(j, k), u, Bk.Term.App{q, m, Bk.Term.Lab{j}}, N, Np.and.l(N.known(u, N), N.known(m, N), h),
          N.both(N.known(m, N), True{}, Np.and.r(N.known(u, N), N.known(m, N), h), {==})))}
    case Bk.Term.Prj{+u} Bk.Term.Var{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Var{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Var{z0}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Ref{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Ref{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Ref{z0}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Ann{+z0, +z1}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Ann{z0, z1}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Ann{z0, z1}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Let{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Let{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Let{z0, z1, z2}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Typ{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Typ{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Typ{z0}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Min{+z0, +z1}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Min{z0, z1}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Min{z0, z1}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.All{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.All{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.All{z0, z1, z2}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Lam{+z0, +z1}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Lam{z0, z1}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Lam{z0, z1}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.App{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.App{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.App{z0, z1, z2}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Sig{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Sig{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Sig{z0, z1, z2}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Prj{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Prj{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Prj{z0}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Enu{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Enu{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Enu{z0}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Lab{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Lab{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Lab{z0}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Mat{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Mat{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Mat{z0, z1, z2}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Efq{}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Efq{}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Efq{}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Eql{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Eql{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Eql{z0, z1, z2}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Rfl{}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Rfl{}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Rfl{}, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Rwt{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, Bk.Term.Rwt{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(Bk.Term.Rwt{z0, z1, z2}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Var{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Var{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Var{z0}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Ref{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Ref{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Ref{z0}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Ann{+z0, +z1}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Ann{z0, z1}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Ann{z0, z1}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Let{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Let{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Let{z0, z1, z2}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Typ{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Typ{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Typ{z0}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Min{+z0, +z1}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Min{z0, z1}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Min{z0, z1}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.All{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.All{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.All{z0, z1, z2}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Lam{+z0, +z1}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Lam{z0, z1}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Lam{z0, z1}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.App{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.App{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.App{z0, z1, z2}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Sig{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Sig{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Sig{z0, z1, z2}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Tup{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Tup{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Tup{z0, z1, z2}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Prj{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Prj{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Prj{z0}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Enu{+z0}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Enu{z0}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Enu{z0}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Mat{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Mat{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Mat{z0, z1, z2}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Efq{}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Efq{}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Efq{}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Eql{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Eql{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Eql{z0, z1, z2}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Rfl{}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Rfl{}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Rfl{}, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Rwt{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, Bk.Term.Rwt{z0, z1, z2}}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(Bk.Term.Rwt{z0, z1, z2}, N), h, g))
    case Bk.Term.Var{+z0} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Var{z0}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Var{z0}, N), N.known(y, N), h, g))
    case Bk.Term.Ref{+z0} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Ref{z0}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Ref{z0}, N), N.known(y, N), h, g))
    case Bk.Term.Ann{+z0, +z1} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Ann{z0, z1}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Ann{z0, z1}, N), N.known(y, N), h, g))
    case Bk.Term.Let{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Let{z0, z1, z2}, N), N.known(y, N), h, g))
    case Bk.Term.Typ{+z0} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Typ{z0}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Typ{z0}, N), N.known(y, N), h, g))
    case Bk.Term.Min{+z0, +z1} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Min{z0, z1}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Min{z0, z1}, N), N.known(y, N), h, g))
    case Bk.Term.All{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, y}, N, ds, es, a, N.both(N.known(Bk.Term.All{z0, z1, z2}, N), N.known(y, N), h, g))
    case Bk.Term.App{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, y}, N, ds, es, a, N.both(N.known(Bk.Term.App{z0, z1, z2}, N), N.known(y, N), h, g))
    case Bk.Term.Sig{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Sig{z0, z1, z2}, N), N.known(y, N), h, g))
    case Bk.Term.Tup{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Tup{z0, z1, z2}, N), N.known(y, N), h, g))
    case Bk.Term.Enu{+z0} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Enu{z0}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Enu{z0}, N), N.known(y, N), h, g))
    case Bk.Term.Lab{+z0} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Lab{z0}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Lab{z0}, N), N.known(y, N), h, g))
    case Bk.Term.Efq{} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Efq{}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Efq{}, N), N.known(y, N), h, g))
    case Bk.Term.Eql{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Eql{z0, z1, z2}, N), N.known(y, N), h, g))
    case Bk.Term.Rfl{} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Rfl{}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Rfl{}, N), N.known(y, N), h, g))
    case Bk.Term.Rwt{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, y}, N, ds, es, a, N.both(N.known(Bk.Term.Rwt{z0, z1, z2}, N), N.known(y, N), h, g))

def redex.same(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, r: Redex(q, f, x, N, ds, es)) -> {El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}:
  K.p2.fst({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}, r)

def redex.in(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, r: Redex(q, f, x, N, ds, es)) -> {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}:
  K.p2.snd({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}, r)

def step.same(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.step(ds, t) == El.Eval.step(es, t) : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Ref{+k}:
      run.same(Bk.Term.Ref{k}, N, ds, es, a, h)
    case Bk.Term.App{+q, +f, +x}:
      %step.same(f, N, ds, es, a, Np.and.l(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, _, El.Eval.vals(es, f, False{}), El.Quan.live(q), El.Eval.step(es, x), El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
      %vals.same(f, False{}, N, ds, es, a, Np.and.l(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), _, El.Quan.live(q), El.Eval.step(es, x), El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
      %step.same(x, N, ds, es, a, Np.and.r(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), _, El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
      %vals.same(x, False{}, N, ds, es, a, Np.and.r(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), _, El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
      %redex.same(q, f, x, N, ds, es, redex(q, f, x, N, ds, es, a, Np.and.l(N.known(f, N), N.known(x, N), h), Np.and.r(N.known(f, N), N.known(x, N), h))) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %step.same(v, N, ds, es, a, Np.and.l(N.known(v, N), N.known(f, N), h)) : {El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == El.Eval.step.let(q, v, f, El.Quan.live(q), _, El.Eval.vals(es, v, False{}), El.Quan.fits(q, v)) : Maybe<Bk.Term>}
      %vals.same(v, False{}, N, ds, es, a, Np.and.l(N.known(v, N), N.known(f, N), h)) : {El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), _, El.Quan.fits(q, v)) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Tup{+q, +x, +y}:
      %step.same(x, N, ds, es, a, Np.and.l(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y)) == El.Eval.step.tup(q, x, y, El.Quan.live(q), _, El.Eval.vals(es, x, False{}), El.Eval.step(es, y)) : Maybe<Bk.Term>}
      %vals.same(x, False{}, N, ds, es, a, Np.and.l(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y)) == El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), _, El.Eval.step(es, y)) : Maybe<Bk.Term>}
      %step.same(y, N, ds, es, a, Np.and.r(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y)) == El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %step.same(e, N, ds, es, a, Np.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)) : {El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{})) == El.Eval.step.rwt(e, P, f, _, El.Eval.vals(es, e, False{})) : Maybe<Bk.Term>}
      %vals.same(e, False{}, N, ds, es, a, Np.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)) : {El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{})) == El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Min{+x, +y}:
      %step.same(x, N, ds, es, a, Np.and.l(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y)) == El.Eval.step.min(x, y, _, El.Eval.vals(es, x, False{}), El.Eval.step(es, y), El.Eval.vals(es, y, False{}), El.Eval.meet(x, y)) : Maybe<Bk.Term>}
      %vals.same(x, False{}, N, ds, es, a, Np.and.l(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y)) == El.Eval.step.min(x, y, El.Eval.step(ds, x), _, El.Eval.step(es, y), El.Eval.vals(es, y, False{}), El.Eval.meet(x, y)) : Maybe<Bk.Term>}
      %step.same(y, N, ds, es, a, Np.and.r(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y)) == El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _, El.Eval.vals(es, y, False{}), El.Eval.meet(x, y)) : Maybe<Bk.Term>}
      %vals.same(y, False{}, N, ds, es, a, Np.and.r(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y)) == El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), _, El.Eval.meet(x, y)) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def App.in(q: Bk.Quan, +f: Bk.Term, -x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(f, N) == True{} : Bool}, g: {N.known(x, N) == True{} : Bool}, i: {one(sf, N) == True{} : Bool}, j: {one(sx, N) == True{} : Bool}, k: {one(r, N) == True{} : Bool}) -> {one(El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, r), N) == True{} : Bool}:
  match sf vf live sx vx:
    case Some{f2} _ _ _ _:
      N.both(N.known(f2, N), N.known(x, N), i, g)
    case None{} False{} _ _ _:
      {==}
    case None{} True{} False{} _ _:
      k
    case None{} True{} True{} Some{x2} _:
      N.both(N.known(f, N), N.known(x2, N), h, j)
    case None{} True{} True{} None{} True{}:
      k
    case None{} True{} True{} None{} False{}:
      {==}

def unlet(b: Bool, -f: Bk.Term, -v: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(El.Term.inst(f, v), N) == True{} : Bool}) -> {one(El.Eval.step.unlet(b, f, v), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def Let.in(-q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, live: Bool, sv: Maybe<Bk.Term>, vv: Bool, fits: Bool, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(v, N) == True{} : Bool}, +g: {N.known(f, N) == True{} : Bool}, i: {one(sv, N) == True{} : Bool}) -> {one(El.Eval.step.let(q, v, f, live, sv, vv, fits), N) == True{} : Bool}:
  match live sv vv:
    case False{} _ _:
      unlet(fits, f, v, N, inst(f, v, N, g, h))
    case True{} Some{v2} _:
      N.both(N.known(v2, N), N.known(f, N), i, g)
    case True{} None{} True{}:
      unlet(fits, f, v, N, inst(f, v, N, g, h))
    case True{} None{} False{}:
      {==}

def tup_b(-q: Bk.Quan, +x: Bk.Term, s: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(x, N) == True{} : Bool}, i: {one(s, N) == True{} : Bool}) -> {one(El.Eval.step.tup_b(q, x, s), N) == True{} : Bool}:
  match s:
    case Some{b2}:
      N.both(N.known(x, N), N.known(b2, N), h, i)
    case None{}:
      {==}

def Tup.in(-q: Bk.Quan, +x: Bk.Term, -y: Bk.Term, live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(x, N) == True{} : Bool}, g: {N.known(y, N) == True{} : Bool}, i: {one(sa, N) == True{} : Bool}, j: {one(sb, N) == True{} : Bool}) -> {one(El.Eval.step.tup(q, x, y, live, sa, va, sb), N) == True{} : Bool}:
  match live sa va:
    case False{} _ _:
      tup_b(q, x, sb, N, h, j)
    case True{} Some{a2} _:
      N.both(N.known(a2, N), N.known(y, N), i, g)
    case True{} None{} True{}:
      tup_b(q, x, sb, N, h, j)
    case True{} None{} False{}:
      {==}

def cast(e: Bk.Term, -f: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(f, N) == True{} : Bool}) -> {one(El.Eval.step.cast(e, f), N) == True{} : Bool}:
  match e:
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

def Rwt.in(e: Bk.Term, -P: Bk.Term, +f: Bk.Term, se: Maybe<Bk.Term>, ve: Bool, +N: List<&2, List<&2, Word(8n)>>, h: {Bool.and(N.known(P, N), N.known(f, N)) == True{} : Bool}, g: {N.known(f, N) == True{} : Bool}, i: {one(se, N) == True{} : Bool}) -> {one(El.Eval.step.rwt(e, P, f, se, ve), N) == True{} : Bool}:
  match se ve:
    case Some{e2} _:
      N.both(N.known(e2, N), Bool.and(N.known(P, N), N.known(f, N)), i, h)
    case None{} True{}:
      cast(e, f, N, g)
    case None{} False{}:
      {==}

def meet.of(i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>, -N: List<&2, List<&2, Word(8n)>>) -> {one(El.Eval.meet.of(i, j), N) == True{} : Bool}:
  match i j:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def meet(x: Bk.Term, y: Bk.Term, -N: List<&2, List<&2, Word(8n)>>) -> {one(El.Eval.meet(x, y), N) == True{} : Bool}:
  match x y:
    case Bk.Term.Lab{+i} Bk.Term.Lab{+j}:
      meet.of(El.Quan.read(i), El.Quan.read(j), N)
    case Bk.Term.Lab{+i} Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Efq{}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Lab{+i} Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Var{+z0} _:
      {==}
    case Bk.Term.Ref{+z0} _:
      {==}
    case Bk.Term.Ann{+z0, +z1} _:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2} _:
      {==}
    case Bk.Term.Typ{+z0} _:
      {==}
    case Bk.Term.Min{+z0, +z1} _:
      {==}
    case Bk.Term.All{+z0, +z1, +z2} _:
      {==}
    case Bk.Term.Lam{+z0, +z1} _:
      {==}
    case Bk.Term.App{+z0, +z1, +z2} _:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2} _:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2} _:
      {==}
    case Bk.Term.Prj{+z0} _:
      {==}
    case Bk.Term.Enu{+z0} _:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2} _:
      {==}
    case Bk.Term.Efq{} _:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2} _:
      {==}
    case Bk.Term.Rfl{} _:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2} _:
      {==}

def Min.in(+x: Bk.Term, -y: Bk.Term, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool, -m: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(x, N) == True{} : Bool}, g: {N.known(y, N) == True{} : Bool}, i: {one(sa, N) == True{} : Bool}, j: {one(sb, N) == True{} : Bool}, k: {one(m, N) == True{} : Bool}) -> {one(El.Eval.step.min(x, y, sa, va, sb, vb, m), N) == True{} : Bool}:
  match sa va sb vb:
    case Some{a2} _ _ _:
      N.both(N.known(a2, N), N.known(y, N), i, g)
    case None{} False{} _ _:
      {==}
    case None{} True{} Some{b2} _:
      N.both(N.known(x, N), N.known(b2, N), h, j)
    case None{} True{} None{} True{}:
      k
    case None{} True{} None{} False{}:
      {==}

def step.in(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {one(El.Eval.step(ds, t), N) == True{} : Bool}:
  match t:
    case Bk.Term.Ann{+x, +T}:
      Np.and.l(N.known(x, N), N.known(T, N), h)
    case Bk.Term.Ref{+k}:
      run.in(Bk.Term.Ref{k}, N, ds, es, a, h)
    case Bk.Term.App{+q, +f, +x}:
      +hf = {Np.and.l(N.known(f, N), N.known(x, N), h) : {N.known(f, N) == True{} : Bool}}
      +hx = {Np.and.r(N.known(f, N), N.known(x, N), h) : {N.known(x, N) == True{} : Bool}}
      App.in(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x), N, hf, hx,
        step.in(f, N, ds, es, a, hf), step.in(x, N, ds, es, a, hx), redex.in(q, f, x, N, ds, es, redex(q, f, x, N, ds, es, a, hf, hx)))
    case Bk.Term.Let{+q, +v, +f}:
      +hv = {Np.and.l(N.known(v, N), N.known(f, N), h) : {N.known(v, N) == True{} : Bool}}
      Let.in(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v), N, hv, Np.and.r(N.known(v, N), N.known(f, N), h), step.in(v, N, ds, es, a, hv))
    case Bk.Term.Tup{+q, +x, +y}:
      +hx = {Np.and.l(N.known(x, N), N.known(y, N), h) : {N.known(x, N) == True{} : Bool}}
      +hy = {Np.and.r(N.known(x, N), N.known(y, N), h) : {N.known(y, N) == True{} : Bool}}
      Tup.in(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), N, hx, hy, step.in(x, N, ds, es, a, hx), step.in(y, N, ds, es, a, hy))
    case Bk.Term.Rwt{+e, +P, +f}:
      +hp = {Np.and.r(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h) : {Bool.and(N.known(P, N), N.known(f, N)) == True{} : Bool}}
      Rwt.in(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}), N, hp, Np.and.r(N.known(P, N), N.known(f, N), hp), step.in(e, N, ds, es, a, Np.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)))
    case Bk.Term.Min{+x, +y}:
      +hx = {Np.and.l(N.known(x, N), N.known(y, N), h) : {N.known(x, N) == True{} : Bool}}
      +hy = {Np.and.r(N.known(x, N), N.known(y, N), h) : {N.known(y, N) == True{} : Bool}}
      Min.in(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y), N, hx, hy, step.in(x, N, ds, es, a, hx), step.in(y, N, ds, es, a, hy), meet(x, y, N))
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# Runs
# ----

# FACT: books that agree on the names of a term run it alike, for any number of steps
def runs(n: Nat, m: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {one(m, N) == True{} : Bool}) -> {El.Eval.run(n, ds, m) == El.Eval.run(n, es, m) : Maybe<Bk.Term>}:
  match n m:
    case 0n _:
      {==}
    case 1n+_ None{}:
      {==}
    case 1n++p Some{+t}:
      %step.same(t, N, ds, es, a, h) : {El.Eval.run(p, ds, El.Eval.step(ds, t)) == El.Eval.run(p, es, _) : Maybe<Bk.Term>}
      runs(p, El.Eval.step(ds, t), N, ds, es, a, step.in(t, N, ds, es, a, h))

# the start of a program has no name but main
def word(n: Nat, w: Word(n), +N: List<&2, List<&2, Word(8n)>>) -> {N.known(Pg.Program.word(n, w), N) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              N.both(N.known(Pg.Program.word(p, t), N), True{}, word(p, t, N), {==})
            case False{}:
              N.both(N.known(Pg.Program.word(p, t), N), True{}, word(p, t, N), {==})

def bytes(i: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>) -> {N.known(Pg.Program.bytes(i), N) == True{} : Bool}:
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      N.both(N.known(Pg.Program.word(8n, b), N), Bool.and(N.known(Pg.Program.bytes(rest), N), True{}), word(8n, b, N),
        N.both(N.known(Pg.Program.bytes(rest), N), True{}, bytes(rest, N), {==}))

# FACT: books that agree on names with main among them run a program alike
def programs(+n: Nat, +i: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.has(N, Pg.Program.name.main()) == True{} : Bool}) -> {El.Eval.steps(n, ds, Pg.Program.start(i)) == El.Eval.steps(n, es, Pg.Program.start(i)) : Maybe<Bk.Term>}:
  runs(n, Some{Pg.Program.start(i)}, N, ds, es, a, N.both(N.has(N, Pg.Program.name.main()), N.known(Pg.Program.bytes(i), N), h, bytes(i, N)))
