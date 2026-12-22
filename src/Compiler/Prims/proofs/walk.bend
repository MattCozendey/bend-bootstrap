# Prims: the case tree of a def on plain arguments
# ================================================
#
# walk is Eval.walk for arguments that are plain or dead. It does not look at
# the quantity of a live one, and it gives a leaf only when no argument is left.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ./ctx.bend as C

# an argument: dead, or live
type A is Data:
  A.d{x: Bk.Term}
  A.l{x: Bk.Term}

def A.term(a: A) -> Bk.Term:
  match a:
    case A.d{x}:
      x
    case A.l{x}:
      x

def terms(as: List<&2, A>) -> List<&2, Bk.Term>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{A.term(a), terms(rest)}

def A.of(q: Bk.Quan, x: Bk.Term) -> A:
  match q:
    case Bk.Quan.Q0{}:
      A.d{x}
    case Bk.Quan.Q1{}:
      A.l{x}
    case Bk.Quan.Q2{}:
      A.l{x}

# the arguments xs without the quantities of the live ones
def flat(xs: List<&2, El.Arg>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{A.of(q, x), flat(rest)}

def A.ok(a: A) -> Data:
  match a:
    case A.d{_}:
      Unit
    case A.l{x}:
      C.Pl(x)

# the live ones are plain
def Oks(as: List<&2, A>) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2(A.ok(a), Oks(rest))

# The walk
# --------

def binds(p: Bk.Quan, a: A) -> Bool:
  match p a:
    case Bk.Quan.Q0{} A.d{_}:
      True{}
    case Bk.Quan.Q1{} A.l{_}:
      True{}
    case Bk.Quan.Q2{} A.l{_}:
      True{}
    case _ _:
      False{}

def leaf(takes: Bool, xs: List<&2, A>, u: Bk.Term) -> Maybe<Maybe<Bk.Term>>:
  match takes xs:
    case True{} Nil{}:
      Some{None{}}
    case False{} Nil{}:
      Some{Some{u}}
    case _ Con{_, _}:
      None{}

# the live variable i of e
def at(e: List<&2, A>, i: Nat) -> Maybe<&2, Bk.Term>:
  match e i:
    case Con{A.l{x}, _} 0n:
      Some{x}
    case Con{_, rest} 1n+p:
      at(rest, p)
    case _ _:
      None{}

def app(node: Bool, live: Bool, a: Maybe<&2, Bk.Term>, r: @+x: Bk.Term -> Maybe<Maybe<Bk.Term>>, s: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match node live a:
    case True{} True{} Some{x}:
      r(x)
    case True{} True{} None{}:
      None{}
    case True{} False{} _:
      None{}
    case False{} _ _:
      s

def walk(+t: Bk.Term, +e: List<&2, A>, +xs: List<&2, A>) -> Maybe<Maybe<Bk.Term>>:
  match t xs:
    case Bk.Term.Lam{p, f} Con{+a, rest}:
      El.Eval.walk.if(binds(p, a), walk(f, Con{a, e}, rest))
    case Bk.Term.Prj{h} Con{A.l{Bk.Term.Tup{Bk.Quan.Q1{}, a, b}}, rest}:
      walk(h, e, Con{A.l{a}, Con{A.l{b}, rest}})
    case Bk.Term.Mat{k, h, m} Con{A.l{Bk.Term.Lab{j}}, rest}:
      El.Eval.walk.pick(Sd.Name.is_eq(j, k), walk(h, e, rest), walk(m, e, Con{A.l{Bk.Term.Lab{j}}, rest}))
    case Bk.Term.App{q, f, Bk.Term.Var{v}} ys:
      app(El.Term.takes(El.Term.head(f)), El.Quan.live(q), at(e, v), x => walk(f, e, Con{A.l{x}, ys}), leaf(False{}, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n)))
    case u ys:
      leaf(El.Term.takes(u), ys, El.Term.subst(u, terms(e), 0n))

# Eval's walk gives the same
# --------------------------

def at.ok(e: List<&2, A>, i: Nat, +x: Bk.Term, +he: Oks(e), +h: {at(e, i) == Some{x} : Maybe<&2, Bk.Term>}) -> K.P2({El.Env.sub(terms(e), i) == x : Bk.Term}, C.Pl(x)):
  match e i:
    case Nil{} +j:
      K.ns2(Bk.Term, x, K.P2({El.Env.sub(terms(Nil{}), j) == x : Bk.Term}, C.Pl(x)), h)
    case Con{A.d{+y}, +rest} 0n:
      K.ns2(Bk.Term, x, K.P2({y == x : Bk.Term}, C.Pl(x)), h)
    case Con{A.l{+y}, +rest} 0n:
      (hy, _) = he
      %K.inj2(Bk.Term, y, x, h) : K.P2({y == _ : Bk.Term}, C.Pl(_))
      ({==}, hy)
    case Con{A.d{+y}, +rest} 1n++p:
      (_, hr) = he
      at.ok(rest, p, x, hr, h)
    case Con{A.l{+y}, +rest} 1n++p:
      (_, hr) = he
      at.ok(rest, p, x, hr, h)

def leaf.ok(ys: List<&2, El.Arg>, -u: Bk.Term, -r: Maybe<Bk.Term>, h: {leaf(False{}, flat(ys), u) == Some{r} : Maybe<Maybe<Bk.Term>>}) -> {Some{Some{El.Term.spine(ys, u)}} == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match ys:
    case Nil{}:
      h
    case Con{El.Arg{+q, +x}, +rest}:
      K.ns(Maybe<Bk.Term>, r, {Some{Some{El.Term.spine(Con{El.Arg{q, x}, rest}, u)}} == Some{r} : Maybe<Maybe<Bk.Term>>}, h)

# a node of the tree that is applied to a variable
def app.at(+ys: List<&2, El.Arg>, +e: List<&2, A>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, -r: Maybe<Bk.Term>, +he: Oks(e), hl: C.Live(q), m: Maybe<&2, Bk.Term>, +hm: {at(e, v) == m : Maybe<&2, Bk.Term>},
  h: {app(True{}, True{}, m, x => walk(f, e, Con{A.l{x}, flat(ys)}), leaf(False{}, flat(ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n))) == Some{r} : Maybe<Maybe<Bk.Term>>},
  ih: @+x: Bk.Term -> C.Pl(x) -> C.Live(q) -> {walk(f, e, Con{A.l{x}, flat(ys)}) == Some{r} : Maybe<Maybe<Bk.Term>>} -> {El.Eval.walk(f, terms(e), Con{El.Arg{q, x}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Some{+x}:
      K.both({El.Env.sub(terms(e), v) == x : Bk.Term}, C.Pl(x), {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}, at.ok(e, v, x, he, hm), ex => px => (
        %Equal.sym(Bk.Term, El.Env.sub(terms(e), v), x, ex) : {El.Eval.walk(f, terms(e), Con{El.Arg{q, _}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}
        ih(x)(px)(hl)(h)))

def app.live(b: Bool, +ys: List<&2, El.Arg>, +e: List<&2, A>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, -r: Maybe<Bk.Term>, +he: Oks(e), +hb: {El.Quan.live(q) == b : Bool},
  h: {app(True{}, b, at(e, v), x => walk(f, e, Con{A.l{x}, flat(ys)}), leaf(False{}, flat(ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n))) == Some{r} : Maybe<Maybe<Bk.Term>>},
  ih: @+x: Bk.Term -> C.Pl(x) -> C.Live(q) -> {walk(f, e, Con{A.l{x}, flat(ys)}) == Some{r} : Maybe<Maybe<Bk.Term>>} -> {El.Eval.walk(f, terms(e), Con{El.Arg{q, x}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      app.at(ys, e, q, f, v, r, he, hb, at(e, v), {==}, h, ih)
    case False{}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)

def app.ok(b: Bool, +ys: List<&2, El.Arg>, +e: List<&2, A>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, -r: Maybe<Bk.Term>, +he: Oks(e),
  h: {app(b, El.Quan.live(q), at(e, v), x => walk(f, e, Con{A.l{x}, flat(ys)}), leaf(False{}, flat(ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n))) == Some{r} : Maybe<Maybe<Bk.Term>>},
  ih: @+x: Bk.Term -> C.Pl(x) -> C.Live(q) -> {walk(f, e, Con{A.l{x}, flat(ys)}) == Some{r} : Maybe<Maybe<Bk.Term>>} -> {El.Eval.walk(f, terms(e), Con{El.Arg{q, x}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk.app(b, El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}), El.Term.spine(ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n))) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      app.live(El.Quan.live(q), ys, e, q, f, v, r, he, {==}, h, ih)
    case False{}:
      leaf.ok(ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n), r, h)

def mat.ok(b: Bool, -w1: Maybe<Maybe<Bk.Term>>, -w2: Maybe<Maybe<Bk.Term>>, -u1: Maybe<Maybe<Bk.Term>>, -u2: Maybe<Maybe<Bk.Term>>, -r: Maybe<Bk.Term>, h: {El.Eval.walk.pick(b, w1, w2) == Some{r} : Maybe<Maybe<Bk.Term>>},
  g1: {w1 == Some{r} : Maybe<Maybe<Bk.Term>>} -> {u1 == Some{r} : Maybe<Maybe<Bk.Term>>}, g2: {w2 == Some{r} : Maybe<Maybe<Bk.Term>>} -> {u2 == Some{r} : Maybe<Maybe<Bk.Term>>}) -> {El.Eval.walk.pick(b, u1, u2) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      g1(h)
    case False{}:
      g2(h)

def walk.ok(t: Bk.Term, +e: List<&2, A>, +ys: List<&2, El.Arg>, -r: Maybe<Bk.Term>, +he: Oks(e), +hy: Oks(flat(ys)), +h: {walk(t, e, flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(t, terms(e), ys) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match t ys:
    case Bk.Term.Lam{Bk.Quan.Q0{}, +f} Nil{}:
      h
    case Bk.Term.Lam{Bk.Quan.Q0{}, +f} Con{El.Arg{Bk.Quan.Q0{}, +x}, +rest}:
      (hx, hr) = hy
      walk.ok(f, Con{A.d{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Term.Lam{Bk.Quan.Q0{}, +f} Con{El.Arg{Bk.Quan.Q1{}, +x}, +rest}:
      h
    case Bk.Term.Lam{Bk.Quan.Q0{}, +f} Con{El.Arg{Bk.Quan.Q2{}, +x}, +rest}:
      h
    case Bk.Term.Lam{Bk.Quan.Q1{}, +f} Nil{}:
      h
    case Bk.Term.Lam{Bk.Quan.Q1{}, +f} Con{El.Arg{Bk.Quan.Q0{}, +x}, +rest}:
      h
    case Bk.Term.Lam{Bk.Quan.Q1{}, +f} Con{El.Arg{Bk.Quan.Q1{}, +x}, +rest}:
      (hx, hr) = hy
      walk.ok(f, Con{A.l{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Term.Lam{Bk.Quan.Q1{}, +f} Con{El.Arg{Bk.Quan.Q2{}, +x}, +rest}:
      (hx, hr) = hy
      walk.ok(f, Con{A.l{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Term.Lam{Bk.Quan.Q2{}, +f} Nil{}:
      h
    case Bk.Term.Lam{Bk.Quan.Q2{}, +f} Con{El.Arg{Bk.Quan.Q0{}, +x}, +rest}:
      h
    case Bk.Term.Lam{Bk.Quan.Q2{}, +f} Con{El.Arg{Bk.Quan.Q1{}, +x}, +rest}:
      (hx, hr) = hy
      %Equal.sym(Bool, El.Term.is_data(x), True{}, C.pl.data(x, hx)) : {El.Eval.walk.if(_, El.Eval.walk(f, Con{x, terms(e)}, rest)) == Some{r} : Maybe<Maybe<Bk.Term>>}
      walk.ok(f, Con{A.l{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Term.Lam{Bk.Quan.Q2{}, +f} Con{El.Arg{Bk.Quan.Q2{}, +x}, +rest}:
      (hx, hr) = hy
      %Equal.sym(Bool, El.Term.is_data(x), True{}, C.pl.data(x, hx)) : {El.Eval.walk.if(_, El.Eval.walk(f, Con{x, terms(e)}, rest)) == Some{r} : Maybe<Maybe<Bk.Term>>}
      walk.ok(f, Con{A.l{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Term.Prj{+f} Nil{}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q0{}, +x}, +rest}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{Bk.Quan.Q0{}, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Var{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Ref{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Ann{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Let{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Typ{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Min{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.All{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Lam{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.App{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Sig{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}}, +rest}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}}, +rest}:
      (hx, hr) = hy
      +hx2 = {hx : C.Pl(Bk.Term.Tup{Bk.Quan.Q1{}, a, b})}
      walk.ok(f, e, Con{El.Arg{Bk.Quan.Q1{}, a}, Con{El.Arg{Bk.Quan.Q1{}, b}, rest}}, r, he, (K.and.l(C.plain(a), C.plain(b), hx2), (K.and.r(C.plain(a), C.plain(b), hx2), hr)), h)
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}}, +rest}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Prj{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Enu{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Lab{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Mat{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Efq{}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Eql{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Rfl{}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Rwt{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Var{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Ref{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Ann{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Let{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Typ{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Min{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.All{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Lam{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.App{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Sig{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}}, +rest}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}}, +rest}:
      (hx, hr) = hy
      +hx2 = {hx : C.Pl(Bk.Term.Tup{Bk.Quan.Q1{}, a, b})}
      walk.ok(f, e, Con{El.Arg{Bk.Quan.Q2{}, a}, Con{El.Arg{Bk.Quan.Q2{}, b}, rest}}, r, he, (K.and.l(C.plain(a), C.plain(b), hx2), (K.and.r(C.plain(a), C.plain(b), hx2), hr)), h)
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}}, +rest}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Prj{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Enu{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Lab{+x0}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Mat{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Efq{}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Eql{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Rfl{}}, +rest}:
      h
    case Bk.Term.Prj{+f} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Rwt{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Nil{}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q0{}, +x}, +rest}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Mat{k, f, g}, terms(e), Con{El.Arg{Bk.Quan.Q0{}, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Var{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Ref{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Ann{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Let{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Typ{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Min{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.All{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Lam{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.App{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Sig{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Tup{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Prj{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Enu{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Lab{+x0}}, +rest}:
      (hx, +hr) = hy
      mat.ok(Sd.Name.is_eq(x0, k), walk(f, e, flat(rest)), walk(g, e, Con{A.l{Bk.Term.Lab{x0}}, flat(rest)}), El.Eval.walk(f, terms(e), rest), El.Eval.walk(g, terms(e), Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Lab{x0}}, rest}), r, h,
        h1 => walk.ok(f, e, rest, r, he, hr, h1), h2 => walk.ok(g, e, Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Lab{x0}}, rest}, r, he, (hx, hr), h2))
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Mat{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Efq{}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Eql{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Rfl{}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Rwt{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Var{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Ref{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Ann{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Let{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Typ{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Min{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.All{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Lam{+x0, +x1}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.App{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Sig{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Tup{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Prj{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Enu{+x0}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Lab{+x0}}, +rest}:
      (hx, +hr) = hy
      mat.ok(Sd.Name.is_eq(x0, k), walk(f, e, flat(rest)), walk(g, e, Con{A.l{Bk.Term.Lab{x0}}, flat(rest)}), El.Eval.walk(f, terms(e), rest), El.Eval.walk(g, terms(e), Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Lab{x0}}, rest}), r, h,
        h1 => walk.ok(f, e, rest, r, he, hr, h1), h2 => walk.ok(g, e, Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Lab{x0}}, rest}, r, he, (hx, hr), h2))
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Mat{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Efq{}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Eql{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Rfl{}}, +rest}:
      h
    case Bk.Term.Mat{+k, +f, +g} Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Rwt{+x0, +x1, +x2}}, +rest}:
      h
    case Bk.Term.Efq{} Nil{}:
      h
    case Bk.Term.Efq{} Con{El.Arg{+q, +x}, +rest}:
      h
    case Bk.Term.App{Bk.Quan.Q0{}, +f, Bk.Term.Var{+v}} +zs:
      app.ok(El.Term.takes(El.Term.head(f)), zs, e, Bk.Quan.Q0{}, f, v, r, he, h, x => px => hl => h1 => K.ff({El.Eval.walk(f, terms(e), Con{El.Arg{Bk.Quan.Q0{}, x}, zs}) == Some{r} : Maybe<Maybe<Bk.Term>>}, hl))
    case Bk.Term.App{Bk.Quan.Q1{}, +f, Bk.Term.Var{+v}} +zs:
      app.ok(El.Term.takes(El.Term.head(f)), zs, e, Bk.Quan.Q1{}, f, v, r, he, h, x => px => hl => h1 => walk.ok(f, e, Con{El.Arg{Bk.Quan.Q1{}, x}, zs}, r, he, (px, hy), h1))
    case Bk.Term.App{Bk.Quan.Q2{}, +f, Bk.Term.Var{+v}} +zs:
      app.ok(El.Term.takes(El.Term.head(f)), zs, e, Bk.Quan.Q2{}, f, v, r, he, h, x => px => hl => h1 => walk.ok(f, e, Con{El.Arg{Bk.Quan.Q2{}, x}, zs}, r, he, (px, hy), h1))
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+x0}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Ref{x0}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+x0, +x1}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Ann{x0, x1}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+x0, +x1, +x2}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Let{x0, x1, x2}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+x0}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Typ{x0}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+x0, +x1}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Min{x0, x1}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.All{+x0, +x1, +x2}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.All{x0, x1, x2}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+x0, +x1}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Lam{x0, x1}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.App{+x0, +x1, +x2}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.App{x0, x1, x2}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+x0, +x1, +x2}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Sig{x0, x1, x2}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+x0, +x1, +x2}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Tup{x0, x1, x2}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+x0}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Prj{x0}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+x0}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Enu{x0}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+x0}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Lab{x0}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+x0, +x1, +x2}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Mat{x0, x1, x2}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Efq{}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+x0, +x1, +x2}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Eql{x0, x1, x2}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Rfl{}}, terms(e), 0n), r, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+x0, +x1, +x2}} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Rwt{x0, x1, x2}}, terms(e), 0n), r, h)
    case Bk.Term.Var{+x0} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Var{x0}, terms(e), 0n), r, h)
    case Bk.Term.Ref{+x0} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Ref{x0}, terms(e), 0n), r, h)
    case Bk.Term.Ann{+x0, +x1} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Ann{x0, x1}, terms(e), 0n), r, h)
    case Bk.Term.Let{+x0, +x1, +x2} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Let{x0, x1, x2}, terms(e), 0n), r, h)
    case Bk.Term.Typ{+x0} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Typ{x0}, terms(e), 0n), r, h)
    case Bk.Term.Min{+x0, +x1} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Min{x0, x1}, terms(e), 0n), r, h)
    case Bk.Term.All{+x0, +x1, +x2} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.All{x0, x1, x2}, terms(e), 0n), r, h)
    case Bk.Term.Sig{+x0, +x1, +x2} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Sig{x0, x1, x2}, terms(e), 0n), r, h)
    case Bk.Term.Tup{+x0, +x1, +x2} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Tup{x0, x1, x2}, terms(e), 0n), r, h)
    case Bk.Term.Enu{+x0} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Enu{x0}, terms(e), 0n), r, h)
    case Bk.Term.Lab{+x0} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Lab{x0}, terms(e), 0n), r, h)
    case Bk.Term.Eql{+x0, +x1, +x2} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Eql{x0, x1, x2}, terms(e), 0n), r, h)
    case Bk.Term.Rfl{} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Rfl{}, terms(e), 0n), r, h)
    case Bk.Term.Rwt{+x0, +x1, +x2} +zs:
      leaf.ok(zs, El.Term.subst(Bk.Term.Rwt{x0, x1, x2}, terms(e), 0n), r, h)
