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
import ./used_names.bend as N
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Theory/proofs/terms.bend as Te
import ../../Naive/proofs/terms.bend as Te2
import ../../Prims/proofs/terms.bend as Te3
import ./terms.bend as Te4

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

def shift(t: Bk.Term, +d: Nat, +c: Nat, +N: List<&2, List<&2, Word(8n)>>, +hh: K1.Yes(N.known(t, N))) -> K1.Yes(N.known(El.Term.shift(t, d, c), N)):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      hh
    case Bk.Term.Ann{+x, +T}:
      K1.and.i(N.known(El.Term.shift(x, d, c), N), N.known(El.Term.shift(T, d, c), N), shift(x, d, c, N, K1.and.l(N.known(x, N), N.known(T, N), hh)), shift(T, d, c, N, K1.and.r(N.known(x, N), N.known(T, N), hh)))
    case Bk.Term.Let{_, +v, +f}:
      K1.and.i(N.known(El.Term.shift(v, d, c), N), N.known(El.Term.shift(f, d, 1n+c), N), shift(v, d, c, N, K1.and.l(N.known(v, N), N.known(f, N), hh)), shift(f, d, 1n+c, N, K1.and.r(N.known(v, N), N.known(f, N), hh)))
    case Bk.Term.Typ{+q}:
      shift(q, d, c, N, hh)
    case Bk.Term.Min{+a, +b}:
      K1.and.i(N.known(El.Term.shift(a, d, c), N), N.known(El.Term.shift(b, d, c), N), shift(a, d, c, N, K1.and.l(N.known(a, N), N.known(b, N), hh)), shift(b, d, c, N, K1.and.r(N.known(a, N), N.known(b, N), hh)))
    case Bk.Term.All{_, +A, +B}:
      K1.and.i(N.known(El.Term.shift(A, d, c), N), N.known(El.Term.shift(B, d, 1n+c), N), shift(A, d, c, N, K1.and.l(N.known(A, N), N.known(B, N), hh)), shift(B, d, 1n+c, N, K1.and.r(N.known(A, N), N.known(B, N), hh)))
    case Bk.Term.Lam{_, +f}:
      shift(f, d, 1n+c, N, hh)
    case Bk.Term.App{_, +f, +x}:
      K1.and.i(N.known(El.Term.shift(f, d, c), N), N.known(El.Term.shift(x, d, c), N), shift(f, d, c, N, K1.and.l(N.known(f, N), N.known(x, N), hh)), shift(x, d, c, N, K1.and.r(N.known(f, N), N.known(x, N), hh)))
    case Bk.Term.Sig{_, +A, +B}:
      K1.and.i(N.known(El.Term.shift(A, d, c), N), N.known(El.Term.shift(B, d, 1n+c), N), shift(A, d, c, N, K1.and.l(N.known(A, N), N.known(B, N), hh)), shift(B, d, 1n+c, N, K1.and.r(N.known(A, N), N.known(B, N), hh)))
    case Bk.Term.Tup{_, +a, +b}:
      K1.and.i(N.known(El.Term.shift(a, d, c), N), N.known(El.Term.shift(b, d, c), N), shift(a, d, c, N, K1.and.l(N.known(a, N), N.known(b, N), hh)), shift(b, d, c, N, K1.and.r(N.known(a, N), N.known(b, N), hh)))
    case Bk.Term.Prj{+h0}:
      shift(h0, d, c, N, hh)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h0, +m0}:
      K1.and.i(N.known(El.Term.shift(h0, d, c), N), N.known(El.Term.shift(m0, d, c), N), shift(h0, d, c, N, K1.and.l(N.known(h0, N), N.known(m0, N), hh)), shift(m0, d, c, N, K1.and.r(N.known(h0, N), N.known(m0, N), hh)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      -t1 = Bool.and(N.known(b, N), N.known(T, N))
      K1.and.i(N.known(El.Term.shift(a, d, c), N), Bool.and(N.known(El.Term.shift(b, d, c), N), N.known(El.Term.shift(T, d, c), N)), shift(a, d, c, N, K1.and.l(N.known(a, N), t1, hh)), K1.and.i(N.known(El.Term.shift(b, d, c), N), N.known(El.Term.shift(T, d, c), N), shift(b, d, c, N, K1.and.l(N.known(b, N), N.known(T, N), K1.and.r(N.known(a, N), t1, hh))), shift(T, d, c, N, K1.and.r(N.known(b, N), N.known(T, N), K1.and.r(N.known(a, N), t1, hh)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e0, +P, +f}:
      -t2 = Bool.and(N.known(P, N), N.known(f, N))
      K1.and.i(N.known(El.Term.shift(e0, d, c), N), Bool.and(N.known(El.Term.shift(P, d, 2n+c), N), N.known(El.Term.shift(f, d, c), N)), shift(e0, d, c, N, K1.and.l(N.known(e0, N), t2, hh)), K1.and.i(N.known(El.Term.shift(P, d, 2n+c), N), N.known(El.Term.shift(f, d, c), N), shift(P, d, 2n+c, N, K1.and.l(N.known(P, N), N.known(f, N), K1.and.r(N.known(e0, N), t2, hh))), shift(f, d, c, N, K1.and.r(N.known(P, N), N.known(f, N), K1.and.r(N.known(e0, N), t2, hh)))))

def sub(e: List<&2, Bk.Term>, i: Nat, +N: List<&2, List<&2, Word(8n)>>, +h: K1.Yes(envs(e, N))) -> K1.Yes(N.known(El.Env.sub(e, i), N)):
  match e i:
    case Nil{} j:
      {==}
    case Con{+x, +rest} 0n:
      K1.and.l(N.known(x, N), envs(rest, N), h)
    case Con{+x, +rest} 1n+j:
      sub(rest, j, N, K1.and.r(N.known(x, N), envs(rest, N), h))

def subst(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +N: List<&2, List<&2, Word(8n)>>, +hh: K1.Yes(N.known(t, N)), +g: K1.Yes(envs(e, N))) -> K1.Yes(N.known(El.Term.subst(t, e, d), N)):
  match t:
    case Bk.Term.Var{+i}:
      By.nat(d, d2 => K1.Yes(N.known(El.Term.lift(e, d2, i), N)), sub(e, i, N, g), +p => By.bool(Nat.is_lt(i, 1n+p), b2 => K1.Yes(N.known(El.Term.lift.at(b2, i, El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), N)), {==}, shift(El.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n, N, sub(e, Nat.sub(i, 1n+p), N, g))))
    case Bk.Term.Ref{_}:
      hh
    case Bk.Term.Ann{+x, +T}:
      K1.and.i(N.known(El.Term.subst(x, e, d), N), N.known(El.Term.subst(T, e, d), N), subst(x, e, d, N, K1.and.l(N.known(x, N), N.known(T, N), hh), g), subst(T, e, d, N, K1.and.r(N.known(x, N), N.known(T, N), hh), g))
    case Bk.Term.Let{_, +v, +f}:
      K1.and.i(N.known(El.Term.subst(v, e, d), N), N.known(El.Term.subst(f, e, 1n+d), N), subst(v, e, d, N, K1.and.l(N.known(v, N), N.known(f, N), hh), g), subst(f, e, 1n+d, N, K1.and.r(N.known(v, N), N.known(f, N), hh), g))
    case Bk.Term.Typ{+q}:
      subst(q, e, d, N, hh, g)
    case Bk.Term.Min{+a, +b}:
      K1.and.i(N.known(El.Term.subst(a, e, d), N), N.known(El.Term.subst(b, e, d), N), subst(a, e, d, N, K1.and.l(N.known(a, N), N.known(b, N), hh), g), subst(b, e, d, N, K1.and.r(N.known(a, N), N.known(b, N), hh), g))
    case Bk.Term.All{_, +A, +B}:
      K1.and.i(N.known(El.Term.subst(A, e, d), N), N.known(El.Term.subst(B, e, 1n+d), N), subst(A, e, d, N, K1.and.l(N.known(A, N), N.known(B, N), hh), g), subst(B, e, 1n+d, N, K1.and.r(N.known(A, N), N.known(B, N), hh), g))
    case Bk.Term.Lam{_, +f}:
      subst(f, e, 1n+d, N, hh, g)
    case Bk.Term.App{_, +f, +x}:
      K1.and.i(N.known(El.Term.subst(f, e, d), N), N.known(El.Term.subst(x, e, d), N), subst(f, e, d, N, K1.and.l(N.known(f, N), N.known(x, N), hh), g), subst(x, e, d, N, K1.and.r(N.known(f, N), N.known(x, N), hh), g))
    case Bk.Term.Sig{_, +A, +B}:
      K1.and.i(N.known(El.Term.subst(A, e, d), N), N.known(El.Term.subst(B, e, 1n+d), N), subst(A, e, d, N, K1.and.l(N.known(A, N), N.known(B, N), hh), g), subst(B, e, 1n+d, N, K1.and.r(N.known(A, N), N.known(B, N), hh), g))
    case Bk.Term.Tup{_, +a, +b}:
      K1.and.i(N.known(El.Term.subst(a, e, d), N), N.known(El.Term.subst(b, e, d), N), subst(a, e, d, N, K1.and.l(N.known(a, N), N.known(b, N), hh), g), subst(b, e, d, N, K1.and.r(N.known(a, N), N.known(b, N), hh), g))
    case Bk.Term.Prj{+h0}:
      subst(h0, e, d, N, hh, g)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h0, +m0}:
      K1.and.i(N.known(El.Term.subst(h0, e, d), N), N.known(El.Term.subst(m0, e, d), N), subst(h0, e, d, N, K1.and.l(N.known(h0, N), N.known(m0, N), hh), g), subst(m0, e, d, N, K1.and.r(N.known(h0, N), N.known(m0, N), hh), g))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      -t1 = Bool.and(N.known(b, N), N.known(T, N))
      K1.and.i(N.known(El.Term.subst(a, e, d), N), Bool.and(N.known(El.Term.subst(b, e, d), N), N.known(El.Term.subst(T, e, d), N)), subst(a, e, d, N, K1.and.l(N.known(a, N), t1, hh), g), K1.and.i(N.known(El.Term.subst(b, e, d), N), N.known(El.Term.subst(T, e, d), N), subst(b, e, d, N, K1.and.l(N.known(b, N), N.known(T, N), K1.and.r(N.known(a, N), t1, hh)), g), subst(T, e, d, N, K1.and.r(N.known(b, N), N.known(T, N), K1.and.r(N.known(a, N), t1, hh)), g)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e0, +P, +f}:
      -t2 = Bool.and(N.known(P, N), N.known(f, N))
      K1.and.i(N.known(El.Term.subst(e0, e, d), N), Bool.and(N.known(El.Term.subst(P, e, 2n+d), N), N.known(El.Term.subst(f, e, d), N)), subst(e0, e, d, N, K1.and.l(N.known(e0, N), t2, hh), g), K1.and.i(N.known(El.Term.subst(P, e, 2n+d), N), N.known(El.Term.subst(f, e, d), N), subst(P, e, 2n+d, N, K1.and.l(N.known(P, N), N.known(f, N), K1.and.r(N.known(e0, N), t2, hh)), g), subst(f, e, d, N, K1.and.r(N.known(P, N), N.known(f, N), K1.and.r(N.known(e0, N), t2, hh)), g)))

def inst(+f: Bk.Term, +v: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, h: K1.Yes(N.known(f, N)), g: K1.Yes(N.known(v, N))) -> K1.Yes(N.known(El.Term.inst(f, v), N)):
  subst(f, Con{v, Nil{}}, 0n, N, h, K1.and.i(N.known(v, N), True{}, g, {==}))

def spine(xs: List<&2, El.Arg>, +t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +h: K1.Yes(args(xs, N)), g: K1.Yes(N.known(t, N))) -> K1.Yes(N.known(El.Term.spine(xs, t), N)):
  match xs:
    case Nil{}:
      g
    case Con{El.Arg{+q, +x}, +rest}:
      spine(rest, Bk.Term.App{q, t, x}, N, K1.and.r(N.known(x, N), args(rest, N), h), K1.and.i(N.known(t, N), N.known(x, N), g, K1.and.l(N.known(x, N), args(rest, N), h)))

def head(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +h: K1.Yes(N.known(t, N))) -> K1.Yes(N.known(El.Term.head(t), N)):
  match t:
    case Bk.Term.App{_, +f, +x}:
      head(f, N, K1.and.l(N.known(f, N), N.known(x, N), h))
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Min{_, _}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Tup{_, _, _}:
      h
    case Bk.Term.Prj{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Mat{_, _, _}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{_, _, _}:
      h

def spread(t: Bk.Term, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: K1.Yes(N.known(t, N)), g: K1.Yes(args(xs, N))) -> K1.Yes(args(El.Term.args(t, xs), N)):
  match t:
    case Bk.Term.App{+q, +f, +x}:
      spread(f, Con{El.Arg{q, x}, xs}, N, K1.and.l(N.known(f, N), N.known(x, N), h), K1.and.i(N.known(x, N), args(xs, N), K1.and.r(N.known(f, N), N.known(x, N), h), g))
    case Bk.Term.Var{_}:
      g
    case Bk.Term.Ref{_}:
      g
    case Bk.Term.Ann{_, _}:
      g
    case Bk.Term.Let{_, _, _}:
      g
    case Bk.Term.Typ{_}:
      g
    case Bk.Term.Min{_, _}:
      g
    case Bk.Term.All{_, _, _}:
      g
    case Bk.Term.Lam{_, _}:
      g
    case Bk.Term.Sig{_, _, _}:
      g
    case Bk.Term.Tup{_, _, _}:
      g
    case Bk.Term.Prj{_}:
      g
    case Bk.Term.Enu{_}:
      g
    case Bk.Term.Lab{_}:
      g
    case Bk.Term.Mat{_, _, _}:
      g
    case Bk.Term.Efq{}:
      g
    case Bk.Term.Eql{_, _, _}:
      g
    case Bk.Term.Rfl{}:
      g
    case Bk.Term.Rwt{_, _, _}:
      g

# Calls
# -----

def walk.if(b: Bool, r: Maybe<Maybe<Bk.Term>>, -N: List<&2, List<&2, Word(8n)>>, h: K1.Yes(two(r, N))) -> K1.Yes(two(El.Eval.walk.if(b, r), N)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def leaf(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, h: K1.Yes(N.known(t, N)), g: K1.Yes(envs(e, N)), k: K1.Yes(args(xs, N))) -> K1.Yes(two(El.Eval.walk.leaf(El.Term.takes(t), xs, Te.spine.subst(xs, t, e)), N)):
  {\{True: \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{False: _ => spine(xs, El.Term.subst(t, e, 0n), N, k, subst(t, e, 0n, N, h, g)); \{}}} : @b2: Bool -> @xs2: List<&2, El.Arg> -> K1.Yes(two(El.Eval.walk.leaf(b2, xs2, Te.spine.subst(xs, t, e)), N))}(El.Term.takes(t), xs)

def walk(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: K1.Yes(N.known(t, N)), +g: K1.Yes(envs(e, N)), +k: K1.Yes(args(xs, N))) -> K1.Yes(two(El.Eval.walk(t, e, xs), N)):
  match t xs:
    case Bk.Term.Lam{+p, +f} Con{El.Arg{+q, +x}, +rest}:
      walk.if(El.Quan.binds(p, q, x), El.Eval.walk(f, Con{x, e}, rest), N,
        walk(f, Con{x, e}, rest, N, h, K1.and.i(N.known(x, N), envs(e, N), K1.and.l(N.known(x, N), args(rest, N), k), g), K1.and.r(N.known(x, N), args(rest, N), k)))
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Tup{+r, +a, +b}}, +rest}:
      +ab = {K1.and.l(Bool.and(N.known(a, N), N.known(b, N)), args(rest, N), k) : K1.Yes(Bool.and(N.known(a, N), N.known(b, N)))}
      walk.if(El.Quan.live(q), El.Eval.walk(f, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}), N,
        walk(f, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}, N, h, g,
          K1.and.i(N.known(a, N), Bool.and(N.known(b, N), args(rest, N)), K1.and.l(N.known(a, N), N.known(b, N), ab), K1.and.i(N.known(b, N), args(rest, N), K1.and.r(N.known(a, N), N.known(b, N), ab), K1.and.r(Bool.and(N.known(a, N), N.known(b, N)), args(rest, N), k)))))
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Lab{+l}}, +rest}:
      walk.if(El.Quan.live(q), El.Eval.walk.pick(Sd.Name.is_eq(l, j), El.Eval.walk(f, e, rest), El.Eval.walk(m, e, xs)), N,
        By.bool(Sd.Name.is_eq(l, j), b2 => K1.Yes(two(El.Eval.walk.pick(b2, El.Eval.walk(f, e, rest), El.Eval.walk(m, e, xs)), N)), walk(f, e, rest, N, K1.and.l(N.known(f, N), N.known(m, N), h), g, k), walk(m, e, xs, N, K1.and.r(N.known(f, N), N.known(m, N), h), g, k)))
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}} +ys:
      By.bool(Te2.takes.head(f), b3 => K1.Yes(two(El.Eval.walk.app(b3, El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}), Te.spine.subst(ys, t, e)), N)), walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}, N, K1.and.l(N.known(f, N), True{}, h), g, K1.and.i(N.known(El.Env.sub(e, v), N), args(ys, N), sub(e, v, N, g), k)), spine(ys, El.Term.subst(t, e, 0n), N, k, subst(t, e, 0n, N, h, g)))
    case Bk.Term.Lam{+p, +f} Nil{}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Nil{}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Lab{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Efq{}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Prj{+f} Con{El.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Nil{}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Tup{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Efq{}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.Mat{+j, +f, +m} Con{El.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      leaf(t, e, xs, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Var{+z0} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Ref{+z0} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Ann{+z0, +z1} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Typ{+z0} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Min{+z0, +z1} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Enu{+z0} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Lab{+z0} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Efq{} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Rfl{} +ys:
      leaf(t, e, ys, N, h, g, k)
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      leaf(t, e, ys, N, h, g, k)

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
      K1.P2(K1.P2({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, K1.Yes(defs(El.Book.get(ds, k), N))), Agree(rest, N, ds, es))

def At(+k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  K1.P2({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, K1.Yes(defs(El.Book.get(ds, k), N)))

def at(M: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(M, N, ds, es), h: K1.Yes(Sd.Names.has(M, k))) -> At(k, N, ds, es):
  match M:
    case Nil{}:
      K1.ff(At(k, N, ds, es), h)
    case Con{+j, +rest}:
      (one, more) = a
      By.bool.of(Sd.Name.is_eq(j, k), b => @g: K1.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> At(k, N, ds, es), e => g => (%Np.name.eq(j, k, e) : At(_, N, ds, es); one), e => g => at(rest, k, N, ds, es, more, g))(h)

def same(-k: List<&2, Word(8n)>, -N: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, a: At(k, N, ds, es)) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  K1.p2.fst({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, K1.Yes(defs(El.Book.get(ds, k), N)), a)

def call.same(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), h: K1.Yes(N.known(t, N))) -> {El.Eval.callWalk(ds, t) == El.Eval.callWalk(es, t) : Maybe<Maybe<Bk.Term>>}:
  -t1 = El.Term.args(t, Nil{})
  {\{Bk.Term.Ref: +k => hh2 => (%same(k, N, ds, es, at(N, k, N, ds, es, a, hh2)) : {El.Eval.callWalk.def(El.Book.get(ds, k), t1) == El.Eval.callWalk.def(_, t1) : Maybe<Maybe<Bk.Term>>}; {==}); \{Bk.Term.Var: _ => hh2 => {==}; \{Bk.Term.Ann: _ => _ => hh2 => {==}; \{Bk.Term.Let: _ => _ => _ => hh2 => {==}; \{Bk.Term.Typ: _ => hh2 => {==}; \{Bk.Term.Min: _ => _ => hh2 => {==}; \{Bk.Term.All: _ => _ => _ => hh2 => {==}; \{Bk.Term.Lam: _ => _ => hh2 => {==}; \{Bk.Term.App: _ => _ => _ => hh2 => {==}; \{Bk.Term.Sig: _ => _ => _ => hh2 => {==}; \{Bk.Term.Tup: _ => _ => _ => hh2 => {==}; \{Bk.Term.Prj: _ => hh2 => {==}; \{Bk.Term.Enu: _ => hh2 => {==}; \{Bk.Term.Lab: _ => hh2 => {==}; \{Bk.Term.Mat: _ => _ => _ => hh2 => {==}; \{Bk.Term.Efq: hh2 => {==}; \{Bk.Term.Eql: _ => _ => _ => hh2 => {==}; \{Bk.Term.Rfl: hh2 => {==}; \{Bk.Term.Rwt: _ => _ => _ => hh2 => {==}; \{}}}}}}}}}}}}}}}}}}}} : @h2: Bk.Term -> @hh2: K1.Yes(N.known(h2, N)) -> {El.Eval.callWalk.head(ds, h2, t1) == El.Eval.callWalk.head(es, h2, t1) : Maybe<Maybe<Bk.Term>>}}(El.Term.head(t), head(t, N, h))

def call.def(m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, h: K1.Yes(defs(m, N)), g: K1.Yes(args(xs, N))) -> K1.Yes(two(El.Eval.callWalk.def(m, xs), N)):
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, +T, +v, _}}:
      walk(v, Nil{}, xs, N, K1.and.r(N.known(T, N), N.known(v, N), h), {==}, g)

# Values
# ------

def vals.same(t: Bk.Term, b: Bool, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(N.known(t, N))) -> {El.Eval.vals(ds, t, b) == El.Eval.vals(es, t, b) : Bool}:
  match t:
    case Bk.Term.Tup{+q, +x, +y}:
      match b:
        case True{}:
          {==}
        case False{}:
          -t1 = Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, b))
          %vals.same(x, b, N, ds, es, a, K1.and.l(N.known(x, N), N.known(y, N), h)) : {Bool.and(t1, El.Eval.vals(ds, y, b)) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Eval.vals(es, y, b)) : Bool}
          %vals.same(y, b, N, ds, es, a, K1.and.r(N.known(x, N), N.known(y, N), h)) : {Bool.and(t1, El.Eval.vals(ds, y, b)) == Bool.and(t1, _) : Bool}
          {==}
    case Bk.Term.App{+q, +f, +x}:
      +l = {El.Eval.vals.app(b, Te3.and.vals(ds, f, q, x), El.Eval.callWalk(ds, t)) : Bool}
      %vals.same(f, True{}, N, ds, es, a, K1.and.l(N.known(f, N), N.known(x, N), h)) : {l == El.Eval.vals.app(b, Bool.and(_, Te3.or.vals(q, es, x)), El.Eval.callWalk(es, t)) : Bool}
      %vals.same(x, False{}, N, ds, es, a, K1.and.r(N.known(f, N), N.known(x, N), h)) : {l == El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), _)), El.Eval.callWalk(es, t)) : Bool}
      %call.same(t, N, ds, es, a, h) : {l == El.Eval.vals.app(b, Te3.and.vals(ds, f, q, x), _) : Bool}
      {==}
    case Bk.Term.Ref{+k}:
      %call.same(t, N, ds, es, a, h) : {El.Eval.vals.ref(b, El.Eval.callWalk(ds, t)) == El.Eval.vals.ref(b, _) : Bool}
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# Steps
# -----

def run.same(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(N.known(t, N))) -> {El.Eval.call(ds, t) == El.Eval.call(es, t) : Maybe<Bk.Term>}:
  %vals.same(t, True{}, N, ds, es, a, h) : {El.Eval.call(ds, t) == El.Eval.call.if(_, El.Eval.callWalk(es, t)) : Maybe<Bk.Term>}
  %call.same(t, N, ds, es, a, h) : {El.Eval.call(ds, t) == El.Eval.call.if(El.Eval.vals(ds, t, True{}), _) : Maybe<Bk.Term>}
  {==}

def run.in(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(N.known(t, N))) -> K1.Yes(one(El.Eval.call(ds, t), N)):
  {\{True: \{Some: \{Some: _ => h3 => h3; \{None: h3 => {==}; \{}}}; \{None: h3 => {==}; \{}}}; \{False: _ => h3 => {==}; \{}}} : @b2: Bool -> @r2: Maybe<Maybe<Bk.Term>> -> @h3: K1.Yes(two(r2, N)) -> K1.Yes(one(El.Eval.call.if(b2, r2), N))}(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t), {\{Bk.Term.Ref: +k => hh2 => call.def(El.Book.get(ds, k), El.Term.args(t, Nil{}), N, K1.p2.snd({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, K1.Yes(defs(El.Book.get(ds, k), N)), at(N, k, N, ds, es, a, hh2)), spread(t, Nil{}, N, h, {==})); \{Bk.Term.Var: _ => hh2 => {==}; \{Bk.Term.Ann: _ => _ => hh2 => {==}; \{Bk.Term.Let: _ => _ => _ => hh2 => {==}; \{Bk.Term.Typ: _ => hh2 => {==}; \{Bk.Term.Min: _ => _ => hh2 => {==}; \{Bk.Term.All: _ => _ => _ => hh2 => {==}; \{Bk.Term.Lam: _ => _ => hh2 => {==}; \{Bk.Term.App: _ => _ => _ => hh2 => {==}; \{Bk.Term.Sig: _ => _ => _ => hh2 => {==}; \{Bk.Term.Tup: _ => _ => _ => hh2 => {==}; \{Bk.Term.Prj: _ => hh2 => {==}; \{Bk.Term.Enu: _ => hh2 => {==}; \{Bk.Term.Lab: _ => hh2 => {==}; \{Bk.Term.Mat: _ => _ => _ => hh2 => {==}; \{Bk.Term.Efq: hh2 => {==}; \{Bk.Term.Eql: _ => _ => _ => hh2 => {==}; \{Bk.Term.Rfl: hh2 => {==}; \{Bk.Term.Rwt: _ => _ => _ => hh2 => {==}; \{}}}}}}}}}}}}}}}}}}}} : @h2: Bk.Term -> @hh2: K1.Yes(N.known(h2, N)) -> K1.Yes(two(El.Eval.callWalk.head(ds, h2, El.Term.args(t, Nil{})), N))}(El.Term.head(t), head(t, N, h)))

def redex.if(b: Bool, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: K1.Yes(N.known(u, N))) -> K1.Yes(one(El.Eval.redex.if(b, u), N)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def Redex(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  K1.P2({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, K1.Yes(one(El.Eval.redex(ds, q, f, x), N)))

def redex.other(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(N.known(t, N))) -> K1.P2({El.Eval.call(ds, t) == El.Eval.call(es, t) : Maybe<Bk.Term>}, K1.Yes(one(El.Eval.call(ds, t), N))):
  Tuple{run.same(t, N, ds, es, a, h), run.in(t, N, ds, es, a, h)}

def redex(+q: Bk.Quan, f: Bk.Term, x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(N.known(f, N)), +g: K1.Yes(N.known(x, N))) -> Redex(q, f, x, N, ds, es):
  match f x:
    case Bk.Term.Lam{+p, +b} +y:
      Tuple{{==}, redex.if(El.Quan.binds(p, q, y), El.Term.inst(b, y), N, inst(b, y, N, h, g))}
    case Bk.Term.Prj{+u} Bk.Term.Tup{+r, +c, +b}:
      Tuple{{==}, redex.if(El.Quan.live(q), Te.App.App(q, r, u, c, b), N,
        K1.and.i(Bool.and(N.known(u, N), N.known(c, N)), N.known(b, N), K1.and.i(N.known(u, N), N.known(c, N), h, K1.and.l(N.known(c, N), N.known(b, N), g)), K1.and.r(N.known(c, N), N.known(b, N), g)))}
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Lab{+j}:
      Tuple{{==}, redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(j, k), u, Bk.Term.App{q, m, x}), N,
        By.bool(Sd.Name.is_eq(j, k), b2 => K1.Yes(N.known(El.Eval.redex.pick(b2, u, Bk.Term.App{q, m, x}), N)), K1.and.l(N.known(u, N), N.known(m, N), h), K1.and.i(N.known(m, N), True{}, K1.and.r(N.known(u, N), N.known(m, N), h), {==})))}
    case Bk.Term.Prj{+u} Bk.Term.Var{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Ref{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Ann{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Let{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Typ{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Min{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.All{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Lam{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.App{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Sig{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Prj{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Enu{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Lab{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Mat{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Efq{}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Eql{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Rfl{}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Rwt{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Var{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Ref{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Ann{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Let{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Typ{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Min{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.All{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Lam{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.App{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Sig{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Tup{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Prj{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Enu{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Mat{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Efq{}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Eql{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Rfl{}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Rwt{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Var{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Ref{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Ann{+z0, +z1} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Let{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Typ{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Min{+z0, +z1} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.All{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.App{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Sig{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Tup{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Enu{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Lab{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Efq{} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Eql{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Rfl{} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Rwt{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, K1.and.i(N.known(f, N), N.known(y, N), h, g))

def step.same(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(N.known(t, N))) -> {El.Eval.step(ds, t) == El.Eval.step(es, t) : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Ref{+k}:
      run.same(t, N, ds, es, a, h)
    case Bk.Term.App{+q, +f, +x}:
      -t8 = El.Eval.step(ds, f)
      -t7 = El.Eval.vals(ds, f, False{})
      -t6 = El.Eval.vals(es, x, False{})
      -t5 = El.Quan.live(q)
      +t4 = K1.and.r(N.known(f, N), N.known(x, N), h)
      +t3 = K1.and.l(N.known(f, N), N.known(x, N), h)
      -t2 = Te4.app.step(q, f, x, ds)
      -t1 = El.Eval.redex(es, q, f, x)
      %step.same(f, N, ds, es, a, t3) : {t2 == El.Eval.step.app(q, f, x, _, El.Eval.vals(es, f, False{}), t5, El.Eval.step(es, x), t6, t1) : Maybe<Bk.Term>}
      %vals.same(f, False{}, N, ds, es, a, t3) : {t2 == El.Eval.step.app(q, f, x, t8, _, t5, El.Eval.step(es, x), t6, t1) : Maybe<Bk.Term>}
      %step.same(x, N, ds, es, a, t4) : {t2 == El.Eval.step.app(q, f, x, t8, t7, t5, _, t6, t1) : Maybe<Bk.Term>}
      %vals.same(x, False{}, N, ds, es, a, t4) : {t2 == El.Eval.step.app(q, f, x, t8, t7, t5, El.Eval.step(ds, x), _, t1) : Maybe<Bk.Term>}
      %K1.p2.fst({El.Eval.redex(ds, q, f, x) == t1 : Maybe<Bk.Term>}, K1.Yes(one(El.Eval.redex(ds, q, f, x), N)), redex(q, f, x, N, ds, es, a, t3, t4)) : {t2 == El.Eval.step.app(q, f, x, t8, t7, t5, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      -t9 = El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v))
      %step.same(v, N, ds, es, a, K1.and.l(N.known(v, N), N.known(f, N), h)) : {t9 == El.Eval.step.let(q, v, f, El.Quan.live(q), _, El.Eval.vals(es, v, False{}), El.Quan.fits(q, v)) : Maybe<Bk.Term>}
      %vals.same(v, False{}, N, ds, es, a, K1.and.l(N.known(v, N), N.known(f, N), h)) : {t9 == El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), _, El.Quan.fits(q, v)) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Tup{+q, +x, +y}:
      -t10 = Te4.tup.live(q, x, y, ds)
      %step.same(x, N, ds, es, a, K1.and.l(N.known(x, N), N.known(y, N), h)) : {t10 == El.Eval.step.tup(q, x, y, El.Quan.live(q), _, El.Eval.vals(es, x, False{}), El.Eval.step(es, y)) : Maybe<Bk.Term>}
      %vals.same(x, False{}, N, ds, es, a, K1.and.l(N.known(x, N), N.known(y, N), h)) : {t10 == El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), _, El.Eval.step(es, y)) : Maybe<Bk.Term>}
      %step.same(y, N, ds, es, a, K1.and.r(N.known(x, N), N.known(y, N), h)) : {t10 == El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      +t12 = K1.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)
      -t11 = El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}))
      %step.same(e, N, ds, es, a, t12) : {t11 == El.Eval.step.rwt(e, P, f, _, El.Eval.vals(es, e, False{})) : Maybe<Bk.Term>}
      %vals.same(e, False{}, N, ds, es, a, t12) : {t11 == El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Min{+x, +y}:
      -t15 = El.Eval.meet(x, y)
      -t14 = El.Eval.vals(es, y, False{})
      -t13 = Te4.min.step(x, y, ds)
      %step.same(x, N, ds, es, a, K1.and.l(N.known(x, N), N.known(y, N), h)) : {t13 == El.Eval.step.min(x, y, _, El.Eval.vals(es, x, False{}), El.Eval.step(es, y), t14, t15) : Maybe<Bk.Term>}
      %vals.same(x, False{}, N, ds, es, a, K1.and.l(N.known(x, N), N.known(y, N), h)) : {t13 == El.Eval.step.min(x, y, El.Eval.step(ds, x), _, El.Eval.step(es, y), t14, t15) : Maybe<Bk.Term>}
      %step.same(y, N, ds, es, a, K1.and.r(N.known(x, N), N.known(y, N), h)) : {t13 == El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _, t14, t15) : Maybe<Bk.Term>}
      %vals.same(y, False{}, N, ds, es, a, K1.and.r(N.known(x, N), N.known(y, N), h)) : {t13 == El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), _, t15) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def unlet(b: Bool, -f: Bk.Term, -v: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: K1.Yes(N.known(El.Term.inst(f, v), N))) -> K1.Yes(one(El.Eval.step.unlet(b, f, v), N)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def tup_b(-q: Bk.Quan, +x: Bk.Term, s: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: K1.Yes(N.known(x, N)), i: K1.Yes(one(s, N))) -> K1.Yes(one(El.Eval.step.tup_b(q, x, s), N)):
  match s:
    case Some{b2}:
      K1.and.i(N.known(x, N), N.known(b2, N), h, i)
    case None{}:
      {==}

def meet(x: Bk.Term, y: Bk.Term, -N: List<&2, List<&2, Word(8n)>>) -> K1.Yes(one(El.Eval.meet(x, y), N)):
  match x y:
    case Bk.Term.Lab{+i} Bk.Term.Lab{+j}:
      {\{Some: _ => \{Some: _ => {==}; \{None: {==}; \{}}}; \{None: _ => {==}; \{}}} : @i2: Maybe<Bk.Quan> -> @j2: Maybe<Bk.Quan> -> K1.Yes(one(El.Eval.meet.of(i2, j2), N))}(El.Quan.read(i), El.Quan.read(j))
    case Bk.Term.Lab{_} Bk.Term.Var{_}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Efq{}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Lab{_} Bk.Term.Rwt{_, _, _}:
      {==}
    case Bk.Term.Var{_} _:
      {==}
    case Bk.Term.Ref{_} _:
      {==}
    case Bk.Term.Ann{_, _} _:
      {==}
    case Bk.Term.Let{_, _, _} _:
      {==}
    case Bk.Term.Typ{_} _:
      {==}
    case Bk.Term.Min{_, _} _:
      {==}
    case Bk.Term.All{_, _, _} _:
      {==}
    case Bk.Term.Lam{_, _} _:
      {==}
    case Bk.Term.App{_, _, _} _:
      {==}
    case Bk.Term.Sig{_, _, _} _:
      {==}
    case Bk.Term.Tup{_, _, _} _:
      {==}
    case Bk.Term.Prj{_} _:
      {==}
    case Bk.Term.Enu{_} _:
      {==}
    case Bk.Term.Mat{_, _, _} _:
      {==}
    case Bk.Term.Efq{} _:
      {==}
    case Bk.Term.Eql{_, _, _} _:
      {==}
    case Bk.Term.Rfl{} _:
      {==}
    case Bk.Term.Rwt{_, _, _} _:
      {==}

def step.in(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(N.known(t, N))) -> K1.Yes(one(El.Eval.step(ds, t), N)):
  match t:
    case Bk.Term.Ann{+x, +T}:
      K1.and.l(N.known(x, N), N.known(T, N), h)
    case Bk.Term.Ref{+k}:
      run.in(t, N, ds, es, a, h)
    case Bk.Term.App{+q, +f, +x}:
      -t1 = El.Eval.redex(ds, q, f, x)
      +hf = {K1.and.l(N.known(f, N), N.known(x, N), h) : K1.Yes(N.known(f, N))}
      +hx = {K1.and.r(N.known(f, N), N.known(x, N), h) : K1.Yes(N.known(x, N))}
      {\{Some: f2 => _ => _ => _ => _ => i2 => j2 => K1.and.i(N.known(f2, N), N.known(x, N), i2, hx); \{None: \{False: _ => _ => _ => i2 => j2 => {==}; \{True: \{False: _ => _ => i2 => j2 => K1.p2.snd({t1 == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, K1.Yes(one(t1, N)), redex(q, f, x, N, ds, es, a, hf, hx)); \{True: \{Some: x2 => _ => i2 => j2 => K1.and.i(N.known(f, N), N.known(x2, N), hf, j2); \{None: \{True: i2 => j2 => K1.p2.snd({t1 == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, K1.Yes(one(t1, N)), redex(q, f, x, N, ds, es, a, hf, hx)); \{False: i2 => j2 => {==}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}} : @sf2: Maybe<Bk.Term> -> @vf2: Bool -> @live2: Bool -> @sx2: Maybe<Bk.Term> -> @vx2: Bool -> @i2: K1.Yes(one(sf2, N)) -> @j2: K1.Yes(one(sx2, N)) -> K1.Yes(one(El.Eval.step.app(q, f, x, sf2, vf2, live2, sx2, vx2, t1), N))}(El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), step.in(f, N, ds, es, a, hf), step.in(x, N, ds, es, a, hx))
    case Bk.Term.Let{+q, +v, +f}:
      +hv = {K1.and.l(N.known(v, N), N.known(f, N), h) : K1.Yes(N.known(v, N))}
      +t2 = unlet(El.Quan.fits(q, v), f, v, N, inst(f, v, N, K1.and.r(N.known(v, N), N.known(f, N), h), hv))
      {\{False: _ => _ => i3 => t2; \{True: \{Some: v2 => _ => i3 => K1.and.i(N.known(v2, N), N.known(f, N), i3, K1.and.r(N.known(v, N), N.known(f, N), h)); \{None: \{True: i3 => t2; \{False: i3 => {==}; \{}}}; \{}}}; \{}}} : @live3: Bool -> @sv2: Maybe<Bk.Term> -> @vv2: Bool -> @i3: K1.Yes(one(sv2, N)) -> K1.Yes(one(El.Eval.step.let(q, v, f, live3, sv2, vv2, El.Quan.fits(q, v)), N))}(El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), step.in(v, N, ds, es, a, hv))
    case Bk.Term.Tup{+q, +x, +y}:
      +hx = {K1.and.l(N.known(x, N), N.known(y, N), h) : K1.Yes(N.known(x, N))}
      +hy = {K1.and.r(N.known(x, N), N.known(y, N), h) : K1.Yes(N.known(y, N))}
      +t3 = tup_b(q, x, El.Eval.step(ds, y), N, hx, step.in(y, N, ds, es, a, hy))
      {\{False: _ => _ => i4 => t3; \{True: \{Some: a2 => _ => i4 => K1.and.i(N.known(a2, N), N.known(y, N), i4, hy); \{None: \{True: i4 => t3; \{False: i4 => {==}; \{}}}; \{}}}; \{}}} : @live4: Bool -> @sa2: Maybe<Bk.Term> -> @va2: Bool -> @i4: K1.Yes(one(sa2, N)) -> K1.Yes(one(El.Eval.step.tup(q, x, y, live4, sa2, va2, El.Eval.step(ds, y)), N))}(El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), step.in(x, N, ds, es, a, hx))
    case Bk.Term.Rwt{+e, +P, +f}:
      -t4 = Bool.and(N.known(P, N), N.known(f, N))
      +hp = {K1.and.r(N.known(e, N), t4, h) : K1.Yes(t4)}
      {\{Some: e2 => _ => i5 => K1.and.i(N.known(e2, N), t4, i5, hp); \{None: \{True: i5 => {\{Bk.Term.Rfl: K1.and.r(N.known(P, N), N.known(f, N), hp); \{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}} : @e3: Bk.Term -> K1.Yes(one(El.Eval.step.cast(e3, f), N))}(e); \{False: i5 => {==}; \{}}}; \{}}} : @se2: Maybe<Bk.Term> -> @ve2: Bool -> @i5: K1.Yes(one(se2, N)) -> K1.Yes(one(El.Eval.step.rwt(e, P, f, se2, ve2), N))}(El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}), step.in(e, N, ds, es, a, K1.and.l(N.known(e, N), t4, h)))
    case Bk.Term.Min{+x, +y}:
      +hx = {K1.and.l(N.known(x, N), N.known(y, N), h) : K1.Yes(N.known(x, N))}
      +hy = {K1.and.r(N.known(x, N), N.known(y, N), h) : K1.Yes(N.known(y, N))}
      {\{Some: a22 => _ => _ => _ => i6 => j3 => K1.and.i(N.known(a22, N), N.known(y, N), i6, hy); \{None: \{False: _ => _ => i6 => j3 => {==}; \{True: \{Some: b2 => _ => i6 => j3 => K1.and.i(N.known(x, N), N.known(b2, N), hx, j3); \{None: \{True: i6 => j3 => meet(x, y, N); \{False: i6 => j3 => {==}; \{}}}; \{}}}; \{}}}; \{}}} : @sa3: Maybe<Bk.Term> -> @va3: Bool -> @sb2: Maybe<Bk.Term> -> @vb2: Bool -> @i6: K1.Yes(one(sa3, N)) -> @j3: K1.Yes(one(sb2, N)) -> K1.Yes(one(El.Eval.step.min(x, y, sa3, va3, sb2, vb2, El.Eval.meet(x, y)), N))}(El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), step.in(x, N, ds, es, a, hx), step.in(y, N, ds, es, a, hy))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# Runs
# ----

# FACT: books that agree on the names of a term run it alike, for any number of steps
def runs(n: Nat, m: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(one(m, N))) -> {El.Eval.run(n, ds, m) == El.Eval.run(n, es, m) : Maybe<Bk.Term>}:
  match n m:
    case 0n _:
      {==}
    case 1n+_ None{}:
      {==}
    case 1n++p Some{+t}:
      %step.same(t, N, ds, es, a, h) : {El.Eval.run(p, ds, El.Eval.step(ds, t)) == El.Eval.run(p, es, _) : Maybe<Bk.Term>}
      runs(p, El.Eval.step(ds, t), N, ds, es, a, step.in(t, N, ds, es, a, h))

# the start of a program has no name but main
def word(n: Nat, w: Word(n), +N: List<&2, List<&2, Word(8n)>>) -> K1.Yes(N.known(Pg.Program.word(n, w), N)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              K1.and.i(N.known(Pg.Program.word(p, t), N), b, word(p, t, N), {==})
            case False{}:
              K1.and.i(N.known(Pg.Program.word(p, t), N), True{}, word(p, t, N), {==})

def bytes(i: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>) -> K1.Yes(N.known(Pg.Program.bytes(i), N)):
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K1.and.i(N.known(Pg.Program.word(8n, b), N), Bool.and(N.known(Pg.Program.bytes(rest), N), True{}), word(8n, b, N), K1.and.i(N.known(Pg.Program.bytes(rest), N), True{}, bytes(rest, N), {==}))

# FACT: books that agree on names with main among them run a program alike
def programs(+n: Nat, +i: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: K1.Yes(Sd.Names.has(N, Pg.Program.name.main()))) -> {El.Eval.steps(n, ds, Pg.Program.start(i)) == El.Eval.steps(n, es, Pg.Program.start(i)) : Maybe<Bk.Term>}:
  runs(n, Some{Pg.Program.start(i)}, N, ds, es, a, K1.and.i(Sd.Names.has(N, Pg.Program.name.main()), N.known(Pg.Program.bytes(i), N), h, bytes(i, N)))
