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
import ../../../Shared/proofs/split.bend as By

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
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      hh
    case Bk.Term.Ann{+x, +T}:
      N.both(N.known(El.Term.shift(x, d, c), N), N.known(El.Term.shift(T, d, c), N), shift(x, d, c, N, Np.and.l(N.known(x, N), N.known(T, N), hh)), shift(T, d, c, N, Np.and.r(N.known(x, N), N.known(T, N), hh)))
    case Bk.Term.Let{_, +v, +f}:
      N.both(N.known(El.Term.shift(v, d, c), N), N.known(El.Term.shift(f, d, 1n+c), N), shift(v, d, c, N, Np.and.l(N.known(v, N), N.known(f, N), hh)), shift(f, d, 1n+c, N, Np.and.r(N.known(v, N), N.known(f, N), hh)))
    case Bk.Term.Typ{+q}:
      shift(q, d, c, N, hh)
    case Bk.Term.Min{+a, +b}:
      N.both(N.known(El.Term.shift(a, d, c), N), N.known(El.Term.shift(b, d, c), N), shift(a, d, c, N, Np.and.l(N.known(a, N), N.known(b, N), hh)), shift(b, d, c, N, Np.and.r(N.known(a, N), N.known(b, N), hh)))
    case Bk.Term.All{_, +A, +B}:
      N.both(N.known(El.Term.shift(A, d, c), N), N.known(El.Term.shift(B, d, 1n+c), N), shift(A, d, c, N, Np.and.l(N.known(A, N), N.known(B, N), hh)), shift(B, d, 1n+c, N, Np.and.r(N.known(A, N), N.known(B, N), hh)))
    case Bk.Term.Lam{_, +f}:
      shift(f, d, 1n+c, N, hh)
    case Bk.Term.App{_, +f, +x}:
      N.both(N.known(El.Term.shift(f, d, c), N), N.known(El.Term.shift(x, d, c), N), shift(f, d, c, N, Np.and.l(N.known(f, N), N.known(x, N), hh)), shift(x, d, c, N, Np.and.r(N.known(f, N), N.known(x, N), hh)))
    case Bk.Term.Sig{_, +A, +B}:
      N.both(N.known(El.Term.shift(A, d, c), N), N.known(El.Term.shift(B, d, 1n+c), N), shift(A, d, c, N, Np.and.l(N.known(A, N), N.known(B, N), hh)), shift(B, d, 1n+c, N, Np.and.r(N.known(A, N), N.known(B, N), hh)))
    case Bk.Term.Tup{_, +a, +b}:
      N.both(N.known(El.Term.shift(a, d, c), N), N.known(El.Term.shift(b, d, c), N), shift(a, d, c, N, Np.and.l(N.known(a, N), N.known(b, N), hh)), shift(b, d, c, N, Np.and.r(N.known(a, N), N.known(b, N), hh)))
    case Bk.Term.Prj{+h0}:
      shift(h0, d, c, N, hh)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h0, +m0}:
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

def subst(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +N: List<&2, List<&2, Word(8n)>>, +hh: {N.known(t, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}) -> {N.known(El.Term.subst(t, e, d), N) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      By.nat(d, d2 => {N.known(El.Term.lift(e, d2, i), N) == True{} : Bool}, sub(e, i, N, g), +p => By.bool(Nat.is_lt(i, 1n+p), b2 => {N.known(El.Term.lift.at(b2, i, El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)), N) == True{} : Bool}, {==}, shift(El.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n, N, sub(e, Nat.sub(i, 1n+p), N, g))))
    case Bk.Term.Ref{_}:
      hh
    case Bk.Term.Ann{+x, +T}:
      N.both(N.known(El.Term.subst(x, e, d), N), N.known(El.Term.subst(T, e, d), N), subst(x, e, d, N, Np.and.l(N.known(x, N), N.known(T, N), hh), g), subst(T, e, d, N, Np.and.r(N.known(x, N), N.known(T, N), hh), g))
    case Bk.Term.Let{_, +v, +f}:
      N.both(N.known(El.Term.subst(v, e, d), N), N.known(El.Term.subst(f, e, 1n+d), N), subst(v, e, d, N, Np.and.l(N.known(v, N), N.known(f, N), hh), g), subst(f, e, 1n+d, N, Np.and.r(N.known(v, N), N.known(f, N), hh), g))
    case Bk.Term.Typ{+q}:
      subst(q, e, d, N, hh, g)
    case Bk.Term.Min{+a, +b}:
      N.both(N.known(El.Term.subst(a, e, d), N), N.known(El.Term.subst(b, e, d), N), subst(a, e, d, N, Np.and.l(N.known(a, N), N.known(b, N), hh), g), subst(b, e, d, N, Np.and.r(N.known(a, N), N.known(b, N), hh), g))
    case Bk.Term.All{_, +A, +B}:
      N.both(N.known(El.Term.subst(A, e, d), N), N.known(El.Term.subst(B, e, 1n+d), N), subst(A, e, d, N, Np.and.l(N.known(A, N), N.known(B, N), hh), g), subst(B, e, 1n+d, N, Np.and.r(N.known(A, N), N.known(B, N), hh), g))
    case Bk.Term.Lam{_, +f}:
      subst(f, e, 1n+d, N, hh, g)
    case Bk.Term.App{_, +f, +x}:
      N.both(N.known(El.Term.subst(f, e, d), N), N.known(El.Term.subst(x, e, d), N), subst(f, e, d, N, Np.and.l(N.known(f, N), N.known(x, N), hh), g), subst(x, e, d, N, Np.and.r(N.known(f, N), N.known(x, N), hh), g))
    case Bk.Term.Sig{_, +A, +B}:
      N.both(N.known(El.Term.subst(A, e, d), N), N.known(El.Term.subst(B, e, 1n+d), N), subst(A, e, d, N, Np.and.l(N.known(A, N), N.known(B, N), hh), g), subst(B, e, 1n+d, N, Np.and.r(N.known(A, N), N.known(B, N), hh), g))
    case Bk.Term.Tup{_, +a, +b}:
      N.both(N.known(El.Term.subst(a, e, d), N), N.known(El.Term.subst(b, e, d), N), subst(a, e, d, N, Np.and.l(N.known(a, N), N.known(b, N), hh), g), subst(b, e, d, N, Np.and.r(N.known(a, N), N.known(b, N), hh), g))
    case Bk.Term.Prj{+h0}:
      subst(h0, e, d, N, hh, g)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h0, +m0}:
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
    case Bk.Term.App{_, +f, +x}:
      head(f, N, Np.and.l(N.known(f, N), N.known(x, N), h))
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

def spread(t: Bk.Term, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(t, N) == True{} : Bool}, g: {args(xs, N) == True{} : Bool}) -> {args(El.Term.args(t, xs), N) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      spread(f, Con{El.Arg{q, x}, xs}, N, Np.and.l(N.known(f, N), N.known(x, N), h), N.both(N.known(x, N), args(xs, N), Np.and.r(N.known(f, N), N.known(x, N), h), g))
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

def walk.if(b: Bool, r: Maybe<Maybe<Bk.Term>>, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}) -> {two(El.Eval.walk.if(b, r), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def leaf(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(t, N) == True{} : Bool}, g: {envs(e, N) == True{} : Bool}, k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk.leaf(El.Term.takes(t), xs, El.Term.spine(xs, El.Term.subst(t, e, 0n))), N) == True{} : Bool}:
  {\{True: \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{False: _ => spine(xs, El.Term.subst(t, e, 0n), N, k, subst(t, e, 0n, N, h, g)); \{}}} : @b2: Bool -> @xs2: List<&2, El.Arg> -> {two(El.Eval.walk.leaf(b2, xs2, El.Term.spine(xs, El.Term.subst(t, e, 0n))), N) == True{} : Bool}}(El.Term.takes(t), xs)

def walk(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(t, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}, +k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk(t, e, xs), N) == True{} : Bool}:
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
      walk.if(El.Quan.live(q), El.Eval.walk.pick(Sd.Name.is_eq(l, j), El.Eval.walk(f, e, rest), El.Eval.walk(m, e, xs)), N,
        By.bool(Sd.Name.is_eq(l, j), b2 => {two(El.Eval.walk.pick(b2, El.Eval.walk(f, e, rest), El.Eval.walk(m, e, xs)), N) == True{} : Bool}, walk(f, e, rest, N, Np.and.l(N.known(f, N), N.known(m, N), h), g, k), walk(m, e, xs, N, Np.and.r(N.known(f, N), N.known(m, N), h), g, k)))
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}} +ys:
      By.bool(El.Term.takes(El.Term.head(f)), b3 => {two(El.Eval.walk.app(b3, El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}), El.Term.spine(ys, El.Term.subst(t, e, 0n))), N) == True{} : Bool}, walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}, N, Np.and.l(N.known(f, N), True{}, h), g, N.both(N.known(El.Env.sub(e, v), N), args(ys, N), sub(e, v, N, g), k)), spine(ys, El.Term.subst(t, e, 0n), N, k, subst(t, e, 0n, N, h, g)))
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
      K.P2(K.P2({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}), Agree(rest, N, ds, es))

def At(+k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  K.P2({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool})

def at(M: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(M, N, ds, es), h: {N.has(M, k) == True{} : Bool}) -> At(k, N, ds, es):
  match M:
    case Nil{}:
      Np.ft(At(k, N, ds, es), h)
    case Con{+j, +rest}:
      (one, more) = a
      By.bool.of(Sd.Name.is_eq(j, k), b => @g: {Bool.or(b, N.has(rest, k)) == True{} : Bool} -> At(k, N, ds, es), e => g => (%Np.name.eq(j, k, e) : At(_, N, ds, es); one), e => g => at(rest, k, N, ds, es, more, g))(h)

def same(-k: List<&2, Word(8n)>, -N: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, a: At(k, N, ds, es)) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  K.p2.fst({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}, a)

def call.same(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.callWalk(ds, t) == El.Eval.callWalk(es, t) : Maybe<Maybe<Bk.Term>>}:
  {\{Bk.Term.Ref: +k => hh2 => (%same(k, N, ds, es, at(N, k, N, ds, es, a, hh2)) : {El.Eval.callWalk.def(El.Book.get(ds, k), El.Term.args(t, Nil{})) == El.Eval.callWalk.def(_, El.Term.args(t, Nil{})) : Maybe<Maybe<Bk.Term>>}; {==}); \{Bk.Term.Var: _ => hh2 => {==}; \{Bk.Term.Ann: _ => _ => hh2 => {==}; \{Bk.Term.Let: _ => _ => _ => hh2 => {==}; \{Bk.Term.Typ: _ => hh2 => {==}; \{Bk.Term.Min: _ => _ => hh2 => {==}; \{Bk.Term.All: _ => _ => _ => hh2 => {==}; \{Bk.Term.Lam: _ => _ => hh2 => {==}; \{Bk.Term.App: _ => _ => _ => hh2 => {==}; \{Bk.Term.Sig: _ => _ => _ => hh2 => {==}; \{Bk.Term.Tup: _ => _ => _ => hh2 => {==}; \{Bk.Term.Prj: _ => hh2 => {==}; \{Bk.Term.Enu: _ => hh2 => {==}; \{Bk.Term.Lab: _ => hh2 => {==}; \{Bk.Term.Mat: _ => _ => _ => hh2 => {==}; \{Bk.Term.Efq: hh2 => {==}; \{Bk.Term.Eql: _ => _ => _ => hh2 => {==}; \{Bk.Term.Rfl: hh2 => {==}; \{Bk.Term.Rwt: _ => _ => _ => hh2 => {==}; \{}}}}}}}}}}}}}}}}}}}} : @h2: Bk.Term -> @hh2: {N.known(h2, N) == True{} : Bool} -> {El.Eval.callWalk.head(ds, h2, El.Term.args(t, Nil{})) == El.Eval.callWalk.head(es, h2, El.Term.args(t, Nil{})) : Maybe<Maybe<Bk.Term>>}}(El.Term.head(t), head(t, N, h))

def call.def(m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, h: {defs(m, N) == True{} : Bool}, g: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.callWalk.def(m, xs), N) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, +T, +v, _}}:
      walk(v, Nil{}, xs, N, Np.and.r(N.known(T, N), N.known(v, N), h), {==}, g)

# Values
# ------

def vals.same(t: Bk.Term, b: Bool, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.vals(ds, t, b) == El.Eval.vals(es, t, b) : Bool}:
  match t:
    case Bk.Term.Tup{+q, +x, +y}:
      match b:
        case True{}:
          {==}
        case False{}:
          %vals.same(x, b, N, ds, es, a, Np.and.l(N.known(x, N), N.known(y, N), h)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, b)), El.Eval.vals(ds, y, b)) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Eval.vals(es, y, b)) : Bool}
          %vals.same(y, b, N, ds, es, a, Np.and.r(N.known(x, N), N.known(y, N), h)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, b)), El.Eval.vals(ds, y, b)) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, b)), _) : Bool}
          {==}
    case Bk.Term.App{+q, +f, +x}:
      +l = {El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), El.Eval.callWalk(ds, t)) : Bool}
      %vals.same(f, True{}, N, ds, es, a, Np.and.l(N.known(f, N), N.known(x, N), h)) : {l == El.Eval.vals.app(b, Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(es, x, False{}))), El.Eval.callWalk(es, t)) : Bool}
      %vals.same(x, False{}, N, ds, es, a, Np.and.r(N.known(f, N), N.known(x, N), h)) : {l == El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), _)), El.Eval.callWalk(es, t)) : Bool}
      %call.same(t, N, ds, es, a, h) : {l == El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), _) : Bool}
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

def run.same(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.call(ds, t) == El.Eval.call(es, t) : Maybe<Bk.Term>}:
  %vals.same(t, True{}, N, ds, es, a, h) : {El.Eval.call(ds, t) == El.Eval.call.if(_, El.Eval.callWalk(es, t)) : Maybe<Bk.Term>}
  %call.same(t, N, ds, es, a, h) : {El.Eval.call(ds, t) == El.Eval.call.if(El.Eval.vals(ds, t, True{}), _) : Maybe<Bk.Term>}
  {==}

def run.in(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {one(El.Eval.call(ds, t), N) == True{} : Bool}:
  {\{True: \{Some: \{Some: _ => h3 => h3; \{None: h3 => {==}; \{}}}; \{None: h3 => {==}; \{}}}; \{False: _ => h3 => {==}; \{}}} : @b2: Bool -> @r2: Maybe<Maybe<Bk.Term>> -> @h3: {two(r2, N) == True{} : Bool} -> {one(El.Eval.call.if(b2, r2), N) == True{} : Bool}}(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t), {\{Bk.Term.Ref: +k => hh2 => call.def(El.Book.get(ds, k), El.Term.args(t, Nil{}), N, K.p2.snd({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}, at(N, k, N, ds, es, a, hh2)), spread(t, Nil{}, N, h, {==})); \{Bk.Term.Var: _ => hh2 => {==}; \{Bk.Term.Ann: _ => _ => hh2 => {==}; \{Bk.Term.Let: _ => _ => _ => hh2 => {==}; \{Bk.Term.Typ: _ => hh2 => {==}; \{Bk.Term.Min: _ => _ => hh2 => {==}; \{Bk.Term.All: _ => _ => _ => hh2 => {==}; \{Bk.Term.Lam: _ => _ => hh2 => {==}; \{Bk.Term.App: _ => _ => _ => hh2 => {==}; \{Bk.Term.Sig: _ => _ => _ => hh2 => {==}; \{Bk.Term.Tup: _ => _ => _ => hh2 => {==}; \{Bk.Term.Prj: _ => hh2 => {==}; \{Bk.Term.Enu: _ => hh2 => {==}; \{Bk.Term.Lab: _ => hh2 => {==}; \{Bk.Term.Mat: _ => _ => _ => hh2 => {==}; \{Bk.Term.Efq: hh2 => {==}; \{Bk.Term.Eql: _ => _ => _ => hh2 => {==}; \{Bk.Term.Rfl: hh2 => {==}; \{Bk.Term.Rwt: _ => _ => _ => hh2 => {==}; \{}}}}}}}}}}}}}}}}}}}} : @h2: Bk.Term -> @hh2: {N.known(h2, N) == True{} : Bool} -> {two(El.Eval.callWalk.head(ds, h2, El.Term.args(t, Nil{})), N) == True{} : Bool}}(El.Term.head(t), head(t, N, h)))

def redex.if(b: Bool, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(u, N) == True{} : Bool}) -> {one(El.Eval.redex.if(b, u), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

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
      Tuple{{==}, redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(j, k), u, Bk.Term.App{q, m, x}), N,
        By.bool(Sd.Name.is_eq(j, k), b2 => {N.known(El.Eval.redex.pick(b2, u, Bk.Term.App{q, m, x}), N) == True{} : Bool}, Np.and.l(N.known(u, N), N.known(m, N), h), N.both(N.known(m, N), True{}, Np.and.r(N.known(u, N), N.known(m, N), h), {==})))}
    case Bk.Term.Prj{+u} Bk.Term.Var{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Ref{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Ann{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Let{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Typ{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Min{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.All{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Lam{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.App{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Sig{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Prj{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Enu{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Lab{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Mat{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Efq{}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Eql{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Rfl{}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Prj{+u} Bk.Term.Rwt{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Var{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Ref{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Ann{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Let{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Typ{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Min{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.All{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Lam{+z0, +z1}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.App{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Sig{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Tup{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Prj{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Enu{+z0}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Mat{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Efq{}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Eql{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Rfl{}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Mat{+k, +u, +m} Bk.Term.Rwt{+z0, +z1, +z2}:
      redex.other(Bk.Term.App{q, f, x}, N, ds, es, a, N.both(N.known(f, N), N.known(x, N), h, g))
    case Bk.Term.Var{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Ref{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Ann{+z0, +z1} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Let{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Typ{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Min{+z0, +z1} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.All{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.App{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Sig{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Tup{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Enu{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Lab{+z0} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Efq{} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Eql{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Rfl{} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))
    case Bk.Term.Rwt{+z0, +z1, +z2} +y:
      redex.other(Bk.Term.App{q, f, y}, N, ds, es, a, N.both(N.known(f, N), N.known(y, N), h, g))

def step.same(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.step(ds, t) == El.Eval.step(es, t) : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Ref{+k}:
      run.same(t, N, ds, es, a, h)
    case Bk.Term.App{+q, +f, +x}:
      %step.same(f, N, ds, es, a, Np.and.l(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, _, El.Eval.vals(es, f, False{}), El.Quan.live(q), El.Eval.step(es, x), El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
      %vals.same(f, False{}, N, ds, es, a, Np.and.l(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), _, El.Quan.live(q), El.Eval.step(es, x), El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
      %step.same(x, N, ds, es, a, Np.and.r(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), _, El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
      %vals.same(x, False{}, N, ds, es, a, Np.and.r(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), _, El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
      %K.p2.fst({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}, redex(q, f, x, N, ds, es, a, Np.and.l(N.known(f, N), N.known(x, N), h), Np.and.r(N.known(f, N), N.known(x, N), h))) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _) : Maybe<Bk.Term>}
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

def unlet(b: Bool, -f: Bk.Term, -v: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(El.Term.inst(f, v), N) == True{} : Bool}) -> {one(El.Eval.step.unlet(b, f, v), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def tup_b(-q: Bk.Quan, +x: Bk.Term, s: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(x, N) == True{} : Bool}, i: {one(s, N) == True{} : Bool}) -> {one(El.Eval.step.tup_b(q, x, s), N) == True{} : Bool}:
  match s:
    case Some{b2}:
      N.both(N.known(x, N), N.known(b2, N), h, i)
    case None{}:
      {==}

def meet(x: Bk.Term, y: Bk.Term, -N: List<&2, List<&2, Word(8n)>>) -> {one(El.Eval.meet(x, y), N) == True{} : Bool}:
  match x y:
    case Bk.Term.Lab{+i} Bk.Term.Lab{+j}:
      {\{Some: _ => \{Some: _ => {==}; \{None: {==}; \{}}}; \{None: _ => {==}; \{}}} : @i2: Maybe<Bk.Quan> -> @j2: Maybe<Bk.Quan> -> {one(El.Eval.meet.of(i2, j2), N) == True{} : Bool}}(El.Quan.read(i), El.Quan.read(j))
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

def step.in(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {one(El.Eval.step(ds, t), N) == True{} : Bool}:
  match t:
    case Bk.Term.Ann{+x, +T}:
      Np.and.l(N.known(x, N), N.known(T, N), h)
    case Bk.Term.Ref{+k}:
      run.in(t, N, ds, es, a, h)
    case Bk.Term.App{+q, +f, +x}:
      +hf = {Np.and.l(N.known(f, N), N.known(x, N), h) : {N.known(f, N) == True{} : Bool}}
      +hx = {Np.and.r(N.known(f, N), N.known(x, N), h) : {N.known(x, N) == True{} : Bool}}
      {\{Some: f2 => _ => _ => _ => _ => i2 => j2 => N.both(N.known(f2, N), N.known(x, N), i2, hx); \{None: \{False: _ => _ => _ => i2 => j2 => {==}; \{True: \{False: _ => _ => i2 => j2 => K.p2.snd({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}, redex(q, f, x, N, ds, es, a, hf, hx)); \{True: \{Some: x2 => _ => i2 => j2 => N.both(N.known(f, N), N.known(x2, N), hf, j2); \{None: \{True: i2 => j2 => K.p2.snd({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}, redex(q, f, x, N, ds, es, a, hf, hx)); \{False: i2 => j2 => {==}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}} : @sf2: Maybe<Bk.Term> -> @vf2: Bool -> @live2: Bool -> @sx2: Maybe<Bk.Term> -> @vx2: Bool -> @i2: {one(sf2, N) == True{} : Bool} -> @j2: {one(sx2, N) == True{} : Bool} -> {one(El.Eval.step.app(q, f, x, sf2, vf2, live2, sx2, vx2, El.Eval.redex(ds, q, f, x)), N) == True{} : Bool}}(El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), step.in(f, N, ds, es, a, hf), step.in(x, N, ds, es, a, hx))
    case Bk.Term.Let{+q, +v, +f}:
      +hv = {Np.and.l(N.known(v, N), N.known(f, N), h) : {N.known(v, N) == True{} : Bool}}
      {\{False: _ => _ => i3 => unlet(El.Quan.fits(q, v), f, v, N, inst(f, v, N, Np.and.r(N.known(v, N), N.known(f, N), h), hv)); \{True: \{Some: v2 => _ => i3 => N.both(N.known(v2, N), N.known(f, N), i3, Np.and.r(N.known(v, N), N.known(f, N), h)); \{None: \{True: i3 => unlet(El.Quan.fits(q, v), f, v, N, inst(f, v, N, Np.and.r(N.known(v, N), N.known(f, N), h), hv)); \{False: i3 => {==}; \{}}}; \{}}}; \{}}} : @live3: Bool -> @sv2: Maybe<Bk.Term> -> @vv2: Bool -> @i3: {one(sv2, N) == True{} : Bool} -> {one(El.Eval.step.let(q, v, f, live3, sv2, vv2, El.Quan.fits(q, v)), N) == True{} : Bool}}(El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), step.in(v, N, ds, es, a, hv))
    case Bk.Term.Tup{+q, +x, +y}:
      +hx = {Np.and.l(N.known(x, N), N.known(y, N), h) : {N.known(x, N) == True{} : Bool}}
      +hy = {Np.and.r(N.known(x, N), N.known(y, N), h) : {N.known(y, N) == True{} : Bool}}
      {\{False: _ => _ => i4 => tup_b(q, x, El.Eval.step(ds, y), N, hx, step.in(y, N, ds, es, a, hy)); \{True: \{Some: a2 => _ => i4 => N.both(N.known(a2, N), N.known(y, N), i4, hy); \{None: \{True: i4 => tup_b(q, x, El.Eval.step(ds, y), N, hx, step.in(y, N, ds, es, a, hy)); \{False: i4 => {==}; \{}}}; \{}}}; \{}}} : @live4: Bool -> @sa2: Maybe<Bk.Term> -> @va2: Bool -> @i4: {one(sa2, N) == True{} : Bool} -> {one(El.Eval.step.tup(q, x, y, live4, sa2, va2, El.Eval.step(ds, y)), N) == True{} : Bool}}(El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), step.in(x, N, ds, es, a, hx))
    case Bk.Term.Rwt{+e, +P, +f}:
      +hp = {Np.and.r(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h) : {Bool.and(N.known(P, N), N.known(f, N)) == True{} : Bool}}
      {\{Some: e2 => _ => i5 => N.both(N.known(e2, N), Bool.and(N.known(P, N), N.known(f, N)), i5, hp); \{None: \{True: i5 => {\{Bk.Term.Rfl: Np.and.r(N.known(P, N), N.known(f, N), hp); \{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}} : @e3: Bk.Term -> {one(El.Eval.step.cast(e3, f), N) == True{} : Bool}}(e); \{False: i5 => {==}; \{}}}; \{}}} : @se2: Maybe<Bk.Term> -> @ve2: Bool -> @i5: {one(se2, N) == True{} : Bool} -> {one(El.Eval.step.rwt(e, P, f, se2, ve2), N) == True{} : Bool}}(El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}), step.in(e, N, ds, es, a, Np.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)))
    case Bk.Term.Min{+x, +y}:
      +hx = {Np.and.l(N.known(x, N), N.known(y, N), h) : {N.known(x, N) == True{} : Bool}}
      +hy = {Np.and.r(N.known(x, N), N.known(y, N), h) : {N.known(y, N) == True{} : Bool}}
      {\{Some: a22 => _ => _ => _ => i6 => j3 => N.both(N.known(a22, N), N.known(y, N), i6, hy); \{None: \{False: _ => _ => i6 => j3 => {==}; \{True: \{Some: b2 => _ => i6 => j3 => N.both(N.known(x, N), N.known(b2, N), hx, j3); \{None: \{True: i6 => j3 => meet(x, y, N); \{False: i6 => j3 => {==}; \{}}}; \{}}}; \{}}}; \{}}} : @sa3: Maybe<Bk.Term> -> @va3: Bool -> @sb2: Maybe<Bk.Term> -> @vb2: Bool -> @i6: {one(sa3, N) == True{} : Bool} -> @j3: {one(sb2, N) == True{} : Bool} -> {one(El.Eval.step.min(x, y, sa3, va3, sb2, vb2, El.Eval.meet(x, y)), N) == True{} : Bool}}(El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), step.in(x, N, ds, es, a, hx), step.in(y, N, ds, es, a, hy))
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
              N.both(N.known(Pg.Program.word(p, t), N), b, word(p, t, N), {==})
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
